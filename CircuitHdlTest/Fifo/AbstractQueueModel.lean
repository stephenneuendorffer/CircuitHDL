-- This file is licensed under the Apache License v2.0 with LLVM Exceptions.
-- See https://llvm.org/LICENSE.txt for license information.
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
--
-- (c) Copyright 2026 Advanced Micro Devices, Inc. or its affiliates

import CircuitHdl.Examples.Fifo.AbstractQueueModel

/-!
Unit tests for the contents model.

As with the counting model, the theorems in `CircuitHdl.Examples.Fifo.AbstractQueueModel` are the
stronger net -- a `push` that prepended, or that dropped the oldest word to make room, fails those
proofs before it fails anything here. These tests sit underneath them.

What they add:

* **Which end, in values rather than in `rest`.** `push_queue` and `pop_queue` pin the two ends,
  but as equations about an arbitrary queue. `pop` of `[11, 22, 33]` being `11` is the same fact
  in a form you can check at a glance -- and it is the fact that separates this from a stack.
* **Overflow.** `popAll_pushAll` is stated only for a stream that fits. What happens to a stream
  that does not is defined but unstated, and the convention matters: this queue refuses at the
  gate, so the **earliest** words survive and the excess is lost on arrival. A lossy ring buffer
  would keep the latest instead. That is a different model, and nothing but these tests says which
  one this is.
* **`popAll` with too little fuel**, which `popAll_queue` does not cover.
-/

namespace CircuitHdl

open AbstractQueueModel

/-! ### An empty queue -/

#guard (empty 4).queue = []
#guard (empty 4).depth = 4
#guard (empty 4).isEmpty
#guard !(empty 4).isFull

/-! ### Which end

New words go to the back, and `pop` takes from the front. Together these are what make it a queue
rather than a stack, and neither is visible from a count.
-/

#guard ((empty 4).push 11).queue = [11]
#guard (((empty 4).push 11).push 22).queue = [11, 22]
#guard ((((empty 4).push 11).push 22).push 33).queue = [11, 22, 33]

-- `pop` hands back the *oldest* word, and the rest in order behind it.
#guard (((empty 4).push 11).push 22).pop = some (11, { depth := 4, queue := [22] })
#guard ((empty 4).push 11).pop = some (11, { depth := 4, queue := [] })
#guard (empty 4).pop = none

-- A stack would answer 33 here. This is the test that tells the two apart.
#guard ((((empty 4).push 11).push 22).push 33).pop.map Prod.fst = some 11

/-! ### Streams in and out -/

#guard ((empty 4).pushAll [1, 2, 3]).queue = [1, 2, 3]
#guard ((empty 4).pushAll [1, 2, 3]).popAll 3 = [1, 2, 3]
#guard ((empty 4).pushAll []).queue = []

-- `popAll` takes a fuel bound. More than enough is harmless; too little truncates, and takes the
-- oldest words -- it does not silently return the whole queue.
#guard ((empty 4).pushAll [7, 8, 9]).popAll 9 = [7, 8, 9]
#guard ((empty 4).pushAll [7, 8, 9]).popAll 2 = [7, 8]
#guard ((empty 4).pushAll [7, 8, 9]).popAll 0 = []

/-! ### Overflow

`popAll_pushAll` is stated only for a stream that fits. Pushing more than the depth is defined,
and this is what it does: the queue refuses at the gate, so the words that survive are the
**earliest** ones and the excess is dropped on arrival.

That is the behaviour a FIFO with back-pressure has -- a producer that is told `ready` is low and
pushes anyway loses the word it was offering, not the word at the head. The opposite convention,
dropping the oldest to make room, is what a lossy ring buffer does and would be a different model
entirely.
-/

#guard ((empty 2).pushAll [1, 2, 3, 4]).queue = [1, 2]
#guard ((empty 2).pushAll [1, 2, 3, 4]).popAll 4 = [1, 2]
#guard ((empty 0).pushAll [1, 2]).queue = []

-- The same thing one push at a time.
#guard ((((empty 2).push 1).push 2).push 3).queue = [1, 2]

/-! ### Underflow -/

#guard (empty 4).popped.queue = []
#guard (empty 4).popped.popped.queue = []
#guard ((empty 4).push 11).popped.queue = []

/-! ### Agreement with the counting model

`counting_push` and `counting_popped` prove the square commutes; these check it on values, and
check it at the edges the theorems leave alone -- a refused push and an ignored pop.
-/

#guard ((empty 4).push 11).counting = { depth := 4, count := 1 }
#guard ((empty 4).pushAll [1, 2, 3]).counting = { depth := 4, count := 3 }
#guard (empty 4).counting = AbstractFifoModel.empty 4

-- Overflowing the queue and saturating the counter agree, which is the edge case neither
-- `counting_push` nor `push_count` covers.
#guard ((empty 2).pushAll [1, 2, 3, 4]).counting = { depth := 2, count := 2 }
#guard ((empty 2).pushAll [1, 2, 3, 4]).counting
     = (AbstractFifoModel.empty 2).push.push.push.push

-- And an ignored pop agrees with an ignored decrement.
#guard (empty 2).popped.counting = (AbstractFifoModel.empty 2).pop

-- `counting_reset` proves the third square; here it is on a queue with something in it, which is
-- the only case where erasing the contents and zeroing the count could have come apart.
#guard ((empty 4).pushAll [1, 2, 3]).reset.counting = (AbstractFifoModel.empty 4).push.push.reset

/-! ### Reset

`push_reset` and `popped_reset` say reset forgets one operation at a time. These run whole
histories into it, and then check the queue is usable afterwards rather than merely empty -- a
model whose reset left `depth` behind would pass the emptiness checks and refuse every subsequent
push.
-/

#guard ((empty 4).pushAll [1, 2, 3]).reset.queue = []
#guard ((empty 4).pushAll [1, 2, 3]).reset.depth = 4
#guard ((empty 4).pushAll [1, 2, 3]).reset.isEmpty
#guard !((empty 4).pushAll [1, 2, 3]).reset.isFull

-- Usable afterwards: the depth survived, so the queue fills again to the same four.
#guard (((empty 4).pushAll [1, 2, 3]).reset.pushAll [7, 8, 9, 10, 11]).queue = [7, 8, 9, 10]

-- Reset from a *full* queue, which is the state a design is least likely to get right.
#guard ((empty 2).pushAll [1, 2]).reset.queue = []
#guard ((empty 2).pushAll [1, 2]).reset.isEmpty

-- Draining after a reset returns nothing, however much fuel it is given. This is
-- `popAll_pushAll_reset` on values, and the property that distinguishes a reset from a drain:
-- the words are gone, not merely unreachable by one pop.
#guard ((empty 4).pushAll [1, 2, 3]).reset.popAll 9 = []
#guard ((empty 4).pushAll [1, 2, 3]).reset.popped.queue = []

-- Resetting an empty queue is a no-op rather than an error, and holding reset changes nothing.
#guard (empty 4).reset.queue = []
#guard ((empty 4).pushAll [1, 2]).reset.reset.queue = []

-- The degenerate depth, where reset and every other operation agree because nothing fits.
#guard (empty 0).reset.queue = []
#guard (empty 0).reset.isEmpty && (empty 0).reset.isFull

end CircuitHdl

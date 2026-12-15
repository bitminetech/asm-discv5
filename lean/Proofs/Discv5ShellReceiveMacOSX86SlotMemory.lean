import Proofs.Discv5ShellReceiveMacOSX86BeforeFrame

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports
open Discv5.Bucket.X86_64 (read_word_unchanged)

namespace Binding

variable {i : Image UInt8} {m n : Mem} {binder stack : Val} {pending : Bool}

/-- The parts of a single import which must survive until dispatch. -/
structure Footprint (base : Val) (i : Image UInt8) (pending : Bool) (keep : Val → Prop) : Prop where
  stub : ∀ j < i.trampolineCode.length, keep (rebaseAddress base i.trampoline + BitVec.ofNat 64 j)
  pointer : ∀ j < 8, keep (rebaseAddress base i.pointerSlot + BitVec.ofNat 64 j)
  code : pending = true → ∀ a bytes ins, (a,bytes,ins) ∈ importCode i →
    ∀ j < bytes.length, keep (rebaseAddress base a + BitVec.ofNat 64 j)
  binderSlot : pending = true → ∀ j < 8, keep (rebaseAddress base intelBinderSlot + BitVec.ofNat 64 j)

structure SlotMemory (base stack binder api : Val) (i : Image UInt8) (m : Mem) (pending : Bool) : Prop where
  executable : loaded m (rebaseAddress base i.trampoline) i.trampolineCode
  pointer : m.readSize .q (rebaseAddress base i.pointerSlot) =
    if pending then rebaseAddress base i.helper else api
  mapping : pending = true → Mapping base binder i m
  target : pending = true → canonical (rebaseAddress base i.helper) = true
  index : pending = true → Separate base i (stack-8)
  cookie : pending = true → Separate base i (stack-16)
  link : pending = true → ∀ j < 8, ∀ k < 8,
    stack + BitVec.ofNat 64 j ≠ rebaseAddress base i.pointerSlot + BitVec.ofNat 64 k

theorem SlotMemory.move {keep : Val → Prop} (h : SlotMemory base stack binder api i m pending)
    (a : Footprint base i pending keep) (same : ∀ z, keep z → n.read z = m.read z) :
    SlotMemory base stack binder api i n pending := by
  refine ⟨fun j hj => (same _ (a.stub j hj)).trans (h.executable j hj),
    (read_word_unchanged _ (fun j hj => same _ (a.pointer j hj))).trans h.pointer,
    ?_,h.target,h.index,h.cookie,h.link⟩
  intro lazy
  have map := h.mapping lazy
  refine ⟨map.member,map.lazySlot,?_,?_,map.common,map.target⟩
  · intro address bytes ins site j hj
    exact (same _ (a.code lazy address bytes ins site j hj)).trans (map.image address bytes ins site j hj)
  exact (read_word_unchanged _ (fun j hj => same _ (a.binderSlot lazy j hj))).trans map.binderSlot

theorem SlotMemory.at_call (h : SlotMemory base stack binder api i s.mem pending)
    (ready : Ready base api i t) (live : s.ms = t.ms) (pc : s.rip = t.rip)
    (pos : s.regs.rsp = stack) :
    SlotState base binder api i s pending ∧
      (pending = true → ∀ j < 8, Outside base i s (s.regs.rsp + BitVec.ofNat 64 j)) := by
  constructor
  · cases pending with
    | false => exact .bound ⟨ready.image,live.trans ready.live,ready.target,
        pc.trans ready.pc,h.executable,h.pointer⟩
    | true =>
      rw [← pos] at h
      exact .lazyBind ⟨h.mapping rfl,live.trans ready.live,pc.trans ready.pc,h.pointer,
        h.target rfl,h.index rfl,h.cookie rfl⟩
  intro lazy j hj
  rw [← pos] at h
  have sep : ∀ a b : Fin 8, BitVec.ofNat 64 a.val ≠ -16 + BitVec.ofNat 64 b.val ∧
      BitVec.ofNat 64 a.val ≠ -8 + BitVec.ofNat 64 b.val := by decide +kernel
  have both := sep ⟨j,hj⟩
  refine ⟨h.link lazy j hj,?_,?_⟩ <;> intro k hk eq
  all_goals simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at eq
  · exact (both ⟨k,hk⟩).1 eq
  · exact (both ⟨k,hk⟩).2 eq

end Binding

end Discv5.ShellReceive.MacOS.X86_64

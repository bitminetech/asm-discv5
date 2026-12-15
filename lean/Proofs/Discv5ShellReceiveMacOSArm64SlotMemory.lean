import Proofs.Discv5ShellReceiveMacOSArm64BeforeFrame

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ENREndpoint.ARM64 (canRead_same read32_same read64_same)

namespace Binding

variable {base slide stack binder api : Address} {s t : State} {m n : Memory}
    {i : Image (BitVec 32)} {pending : Bool}

def Cover (keep : Address → Prop) (p : Address) (n : Nat) :=
  ∀ j < n, keep (p + BitVec.ofNat 64 j)

structure Footprint (slide : Address) (i : Image (BitVec 32)) (pending : Bool)
    (keep : Address → Prop) : Prop where
  stub : ∀ j : Fin 3, Cover keep (i.trampoline + BitVec.ofNat 64 (4*j.val) + slide) 4
  pointer : Cover keep (i.pointerSlot+slide) 8
  code : pending = true → ∀ p word, (p,word) ∈ importSites i → Cover keep (p+slide) 4
  literal : pending = true → Cover keep (i.helper+slide+8) 4
  binderSlot : pending = true → Cover keep (armBinderSlot+slide) 8

structure SlotMemory (slide stack binder api : Address) (i : Image (BitVec 32)) (s : State)
    (pending : Bool) : Prop where
  executable : ∀ j : Fin 3,
    let p := i.trampoline + BitVec.ofNat 64 (4*j.val) + slide
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = i.trampolineCode[j.val]!
  pointer : s.mem.canRead (i.pointerSlot+slide) 8 = true ∧
    s.mem.read64 (i.pointerSlot+slide) = if pending then i.helper+slide else api
  mapping : pending = true → Mapping slide i s.mem
  writable : pending = true → s.mem.canWrite (i.pointerSlot + slide) 8 = true
  literal : pending = true → s.mem.canRead (i.helper + slide + 8) 4 = true ∧
    s.mem.read32 (i.helper + slide + 8) = i.helperCode[2]!
  area : pending = true → Area slide binder i {s with sp := stack}

theorem SlotMemory.move {keep : Address → Prop} (h : SlotMemory slide stack binder api i s pending)
    (a : Footprint slide i pending keep) (same : ∀ z, keep z → t.mem.cells z = s.mem.cells z)
    (perm : ∀ test p n, t.mem.allPerm test p n = s.mem.allPerm test p n) :
    SlotMemory slide stack binder api i t pending := by
  have cells {p : Address} {n : Nat} (grant : Cover keep p n) :
      ∀ j < n, t.mem.cells (p + BitVec.ofNat 64 j) = s.mem.cells (p + BitVec.ofNat 64 j) :=
    fun j hj => same _ (grant j hj)
  have instr {p : Address} {word : BitVec 32} (grant : Cover keep p 4)
      (code : p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = word) :
      p.toNat % 4 = 0 ∧ t.mem.canExec p 4 = true ∧ t.mem.read32 p = word :=
    ⟨code.1,(perm _ _ _).trans code.2.1,(read32_same _ (cells grant)).trans code.2.2⟩
  refine ⟨fun j => instr (a.stub j) (h.executable j),
    ⟨(canRead_same _ _ (cells a.pointer)).trans h.pointer.1,
      (read64_same _ (cells a.pointer)).trans h.pointer.2⟩,?_,
    fun lazy => (perm _ _ _).trans (h.writable lazy),?_,?_⟩
  · intro lazy
    have map := h.mapping lazy
    exact ⟨map.image,map.lazySlot,fun p word site =>
      instr (a.code lazy p word site) (map.executable p word site)⟩
  · intro lazy
    have literal := cells (a.literal lazy)
    exact ⟨(canRead_same _ _ literal).trans (h.literal lazy).1,
      (read32_same _ literal).trans (h.literal lazy).2⟩
  · intro lazy
    have area := h.area lazy
    have slot := cells (a.binderSlot lazy)
    exact ⟨area.aligned,(perm _ _ _).trans area.left,(perm _ _ _).trans area.right,
      area.codeLeft,area.codeRight,(canRead_same _ _ slot).trans area.readable,
      (read64_same _ slot).trans area.pointer,area.disjointLeft,area.disjointRight⟩

theorem SlotMemory.at_call (h : SlotMemory (base-Linked.base) stack binder api i s pending)
    (ready : Ready (base-Linked.base) api i t) (live : s.status = t.status) (pc : s.pc = t.pc)
    (pos : s.sp = stack) : SlotState base binder api i s pending := by
  cases pending with
  | false => exact .bound ⟨ready.image,live.trans ready.live,ready.aligned,
      pc.trans ready.pc,h.executable,h.pointer⟩
  | true =>
    rw [← pos] at h
    exact .lazyBind ⟨h.mapping rfl,ready.aligned,live.trans ready.live,pc.trans ready.pc,
      h.pointer,h.writable rfl,h.literal rfl,h.area rfl⟩

end Binding

end Discv5.ShellReceive.MacOS.ARM64

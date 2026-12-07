import Proofs.Discv5ENREndpointARM64Contract

namespace Discv5.ENREndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.StoreBE.ARM64 (writeBytes_commute_patch)
open Discv5.Bucket.ARM64 (write64_bytes wordBytes)

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def Separate (a : Addr) (event : Observation) : Prop :=
  (∀ k < 4, event.pc + BitVec.ofNat 64 k ≠ a) ∧
  (∀ p w, event.read = some (p,w) → ∀ k < w, p + BitVec.ofNat 64 k ≠ a) ∧
  (∀ p w, event.write = some (p,w) → ∀ k < w, p + BitVec.ofNat 64 k ≠ a)

@[local simp] private theorem mem_setMem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl

@[local simp] private theorem flags_setMem (s : State) (m : Memory) : (s.setMem m).pstate = s.pstate := rfl

@[local simp] private theorem pc_setMem (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl

@[local simp] private theorem read64_setMem (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := by cases r <;> rfl

@[local simp] private theorem readReg_setMem (s : State) (m : Memory) (w : Width) (r : Reg) :
    (s.setMem m).readReg w r = s.readReg w r := by cases w <;> cases r <;> rfl

private theorem cells_patch (m : Memory) (a p : Addr) (b : BitVec 8) (w : Nat)
    (outside : ∀ k < w, p + BitVec.ofNat 64 k ≠ a) :
    ∀ k < w, (m.write8 a b).cells (p + BitVec.ofNat 64 k) = m.cells (p + BitVec.ofNat 64 k) := by
  intro k fit
  simp [Memory.write8, outside k fit]

private theorem write64_patch (m : Memory) (a p : Addr) (b : BitVec 8) (x : Addr)
    (outside : ∀ k < 8, p + BitVec.ofNat 64 k ≠ a) :
    (m.write8 a b).write64 p x = (m.write64 p x).write8 a b := by
  rw [write64_bytes, write64_bytes]
  exact writeBytes_commute_patch m p a (wordBytes x) b (fun i h => (outside i h).symm)

private theorem write32_patch (m : Memory) (a p : Addr) (b : BitVec 8) (x : BitVec 32)
    (outside : ∀ k < 4, p + BitVec.ofNat 64 k ≠ a) :
    (m.write8 a b).write32 p x = (m.write32 p x).write8 a b := by
  rw [write32_bytes, write32_bytes]
  exact writeBytes_commute_patch m p a (word32Bytes x) b (fun i h => (outside i h).symm)

private theorem patch_writable (m : Memory) (a p : Addr) (b : BitVec 8) (width : Nat) :
    (m.write8 a b).canWrite p width = m.canWrite p width := by
  have same : Frame a m (m.write8 a b) := by
    have update := Frame.write (base := a) m 0 [b] (by change 1 ≤ 32; decide)
    change Frame a m (m.write8 (a + 0#64) b) at update
    simpa only [BitVec.add_zero] using update
  exact canWrite_frame same width

private theorem fetch_patch {base : Addr} {s : State} {i : Instr} {a : Addr} {b : BitVec 8}
    (fetched : (program base).fetchMem s.mem s.pc = some i)
    (apart : ∀ k < 4, s.pc + BitVec.ofNat 64 k ≠ a) :
    (program base).fetchMem (patch s a b).mem (patch s a b).pc = some i := by
  have same := cells_patch s.mem a s.pc b 4 apart
  have code := read32_same _ same
  have perm := allPerm_same (·.x) _ _ same
  change (program base).fetchMem (s.mem.write8 a b) s.pc = _
  simp only [Program.fetchMem, code, Memory.canExec, perm] at fetched ⊢
  exact fetched

private theorem observe_patch (s : State) (a : Addr) (b : BitVec 8) (i : Instr) :
    observe (patch s a b) i = observe s i := by
  unfold observe
  split <;> rfl

private theorem narrowed_tail {a p : Addr} (outside : ∀ i < 16, p + BitVec.ofNat 64 i ≠ a) :
    ∀ i < 8, p + 8#64 + BitVec.ofNat 64 i ≠ a := by
  intro i fits
  rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact outside _ (by omega)

private theorem load64_patch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (dst src : BitVec 5) (off : Addr)
    (outside : ∀ k < 8, s.readReg64 (.gpr src) + off + BitVec.ofNat 64 k ≠ a) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) (patch s a b) =
      patch ((program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s) a b := by
  let p := s.readReg64 (.gpr src) + off
  have agreement := cells_patch s.mem a p b 8 outside
  have perm := canRead_same _ _ agreement
  have value := read64_same _ agreement
  by_cases permitted : s.mem.canRead p 8 = true
  · have patched : (patch s a b).mem.canRead ((patch s a b).readReg64 (.gpr src) + off) 8 = true :=
      perm.trans permitted
    rw [load64 _ _ _ _ _ patched, load64 _ _ _ _ _ permitted]
    change ((patch s a b).writeReg64 (.gpr dst) ((s.mem.write8 a b).read64 p)).advancePC = _
    rw [value]
    rfl
  · simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, patch, p, permitted, show (s.mem.write8 a b).canRead (s.readReg64 (.gpr src) + off) 8 =
        s.mem.canRead (s.readReg64 (.gpr src) + off) 8 from perm] <;> rfl

private theorem load32_patch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (dst src : BitVec 5) (off : Addr)
    (outside : ∀ k < 4, s.readReg64 (.gpr src) + off + BitVec.ofNat 64 k ≠ a) :
    (program base).evalInst (.ldr .W32 .W32 false (.gpr dst) (.Offset (.gpr src) off)) (patch s a b) =
      patch ((program base).evalInst (.ldr .W32 .W32 false (.gpr dst) (.Offset (.gpr src) off)) s) a b := by
  let p := s.readReg64 (.gpr src) + off
  have agreement := cells_patch s.mem a p b 4 outside
  have perm := canRead_same _ _ agreement
  have value := read32_same _ agreement
  by_cases permitted : s.mem.canRead p 4 = true
  · have patched : (patch s a b).mem.canRead ((patch s a b).readReg64 (.gpr src) + off) 4 = true :=
      perm.trans permitted
    rw [load32 _ _ _ _ _ patched, load32 _ _ _ _ _ permitted]
    change ((patch s a b).writeReg64 (.gpr dst) (((s.mem.write8 a b).read32 p).zeroExtend 64)).advancePC = _
    rw [value]
    rfl
  · simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, patch, p, permitted, show (s.mem.write8 a b).canRead (s.readReg64 (.gpr src) + off) 4 =
        s.mem.canRead (s.readReg64 (.gpr src) + off) 4 from perm] <;> rfl

private theorem store64_patch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (src dst : BitVec 5) (off : Addr)
    (outside : ∀ k < 8, s.readReg64 (.gpr dst) + off + BitVec.ofNat 64 k ≠ a) :
    (program base).evalInst (.str .X64 (.gpr src) (.Offset (.gpr dst) off)) (patch s a b) =
      patch ((program base).evalInst (.str .X64 (.gpr src) (.Offset (.gpr dst) off)) s) a b := by
  let p := s.readReg64 (.gpr dst) + off
  have perm := patch_writable s.mem a p b 8
  have memory := write64_patch s.mem a p b (s.readReg64 (.gpr src)) outside
  by_cases permitted : s.mem.canWrite p 8 = true
  · have patched : (patch s a b).mem.canWrite ((patch s a b).readReg64 (.gpr dst) + off) 8 = true :=
      perm.trans permitted
    rw [store64 _ _ _ _ _ patched, store64 _ _ _ _ _ permitted]
    change (s.setMem ((s.mem.write8 a b).write64 p (s.readReg64 (.gpr src)))).advancePC = _
    rw [memory]
    rfl
  · simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, patch, p, permitted, show (s.mem.write8 a b).canWrite (s.readReg64 (.gpr dst) + off) 8 =
        s.mem.canWrite (s.readReg64 (.gpr dst) + off) 8 from perm] <;> rfl

private theorem store32_patch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (src dst : BitVec 5) (off : Addr)
    (outside : ∀ k < 4, s.readReg64 (.gpr dst) + off + BitVec.ofNat 64 k ≠ a) :
    (program base).evalInst (.str .W32 (.gpr src) (.Offset (.gpr dst) off)) (patch s a b) =
      patch ((program base).evalInst (.str .W32 (.gpr src) (.Offset (.gpr dst) off)) s) a b := by
  let p := s.readReg64 (.gpr dst) + off
  have perm := patch_writable s.mem a p b 4
  have memory := write32_patch s.mem a p b (s.readReg32 (.gpr src)) outside
  by_cases permitted : s.mem.canWrite p 4 = true
  · have patched : (patch s a b).mem.canWrite ((patch s a b).readReg64 (.gpr dst) + off) 4 = true :=
      perm.trans permitted
    rw [store32 _ _ _ _ _ patched, store32 _ _ _ _ _ permitted]
    change (s.setMem ((s.mem.write8 a b).write32 p (s.readReg32 (.gpr src)))).advancePC = _
    rw [memory]
    rfl
  · simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, patch, p, permitted, show (s.mem.write8 a b).canWrite (s.readReg64 (.gpr dst) + off) 4 =
        s.mem.canWrite (s.readReg64 (.gpr dst) + off) 4 from perm] <;> rfl

private theorem load_pair_patch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (dst₀ dst₁ src : BitVec 5) (off : Addr)
    (outside : ∀ k < 16, s.readReg64 (.gpr src) + off + BitVec.ofNat 64 k ≠ a) :
    (program base).evalInst (.ldp .W64 false (.gpr dst₀) (.gpr dst₁) (.Offset (.gpr src) off)) (patch s a b) =
      patch ((program base).evalInst (.ldp .W64 false (.gpr dst₀) (.gpr dst₁) (.Offset (.gpr src) off)) s) a b := by
  let p := s.readReg64 (.gpr src) + off
  have agreement₀ := cells_patch s.mem a p b 8 (fun k fit => outside k (by omega))
  have agreement₁ := cells_patch s.mem a (p + 8#64) b 8 (narrowed_tail outside)
  have perm₀ := canRead_same _ _ agreement₀
  have perm₁ := canRead_same _ _ agreement₁
  have value₀ := read64_same _ agreement₀
  have value₁ := read64_same _ agreement₁
  by_cases first : s.mem.canRead p 8 = true
  · by_cases second : s.mem.canRead (p + 8#64) 8 = true
    · have patch₀ : (patch s a b).mem.canRead ((patch s a b).readReg64 (.gpr src) + off) 8 = true :=
        perm₀.trans first
      have patch₁ : (patch s a b).mem.canRead ((patch s a b).readReg64 (.gpr src) + off + 8#64) 8 = true :=
        perm₁.trans second
      rw [load_pair _ _ _ _ _ _ patch₀ patch₁, load_pair _ _ _ _ _ _ first second]
      change (((patch s a b).writeReg64 (.gpr dst₀) ((s.mem.write8 a b).read64 p)).writeReg64
        (.gpr dst₁) ((s.mem.write8 a b).read64 (p + 8#64))).advancePC = _
      rw [value₀, value₁]
      rfl
    · simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        evalAddrMode, patch, p, first, second,
        show (s.mem.write8 a b).canRead (s.readReg64 (.gpr src) + off) 8 = _ from perm₀,
        show (s.mem.write8 a b).canRead (s.readReg64 (.gpr src) + off + 8#64) 8 = _ from perm₁] <;> rfl
  · simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, patch, p, first,
      show (s.mem.write8 a b).canRead (s.readReg64 (.gpr src) + off) 8 = _ from perm₀] <;> rfl

private theorem store_pair_patch (base : Addr) (s : State) (a : Addr) (b : BitVec 8)
    (src₀ src₁ : Reg) (dst : BitVec 5) (off : Addr)
    (outside : ∀ k < 16, s.readReg64 (.gpr dst) + off + BitVec.ofNat 64 k ≠ a) :
    (program base).evalInst (.stp .W64 src₀ src₁ (.Offset (.gpr dst) off)) (patch s a b) =
      patch ((program base).evalInst (.stp .W64 src₀ src₁ (.Offset (.gpr dst) off)) s) a b := by
  let p := s.readReg64 (.gpr dst) + off
  have perm₀ := patch_writable s.mem a p b 8
  have perm₁ := patch_writable s.mem a (p + 8#64) b 8
  have firstWrite := write64_patch s.mem a p b (s.readReg64 src₀) (fun k fit => outside k (by omega))
  have secondWrite := write64_patch (s.mem.write64 p (s.readReg64 src₀)) a (p + 8#64) b
    (s.readReg64 src₁) (narrowed_tail outside)
  by_cases first : s.mem.canWrite p 8 = true
  · by_cases second : s.mem.canWrite (p + 8#64) 8 = true
    · have patch₀ : (patch s a b).mem.canWrite ((patch s a b).readReg64 (.gpr dst) + off) 8 = true :=
        perm₀.trans first
      have patch₁ : (patch s a b).mem.canWrite ((patch s a b).readReg64 (.gpr dst) + off + 8#64) 8 = true :=
        perm₁.trans second
      rw [store_pair _ _ _ _ _ _ patch₀ patch₁, store_pair _ _ _ _ _ _ first second]
      change (s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 src₀)).write64
        (p + 8#64) (s.readReg64 src₁))).advancePC = _
      rw [firstWrite, secondWrite]
      rfl
    · simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        evalAddrMode, patch, p, first, second,
        show (s.mem.write8 a b).canWrite (s.readReg64 (.gpr dst) + off) 8 = _ from perm₀,
        show (s.mem.write8 a b).canWrite (s.readReg64 (.gpr dst) + off + 8#64) 8 = _ from perm₁] <;> rfl
  · simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, patch, p, first,
      show (s.mem.write8 a b).canWrite (s.readReg64 (.gpr dst) + off) 8 = _ from perm₀] <;> rfl

private theorem instruction_patch (base : Addr) (s : State) (i : Instr) (a : Addr) (b : BitVec 8)
    (body : i ∈ instructions) (outside : Separate a (observe s i)) :
    (program base).evalInst i (patch s a b) = patch ((program base).evalInst i s) a b := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at body
  rcases body with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact store_pair_patch base s a b _ _ _ _ (outside.2.2 _ _ rfl)
  · exact store_pair_patch base s a b _ _ _ _ (outside.2.2 _ _ rfl)
  · exact load64_patch base s a b _ _ _ (outside.2.1 _ _ rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · exact load64_patch base s a b _ _ _ (outside.2.1 _ _ rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · exact store64_patch base s a b _ _ _ (outside.2.2 _ _ rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · exact store64_patch base s a b _ _ _ (outside.2.2 _ _ rfl)
  · exact load32_patch base s a b _ _ _ (outside.2.1 _ _ rfl)
  · exact store32_patch base s a b _ _ _ (outside.2.2 _ _ rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · exact load64_patch base s a b _ _ _ (outside.2.1 _ _ rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · exact load64_patch base s a b _ _ _ (outside.2.1 _ _ rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · exact store64_patch base s a b _ _ _ (outside.2.2 _ _ rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · exact store64_patch base s a b _ _ _ (outside.2.2 _ _ rfl)
  · exact load_pair_patch base s a b _ _ _ _ (outside.2.1 _ _ rfl)
  · exact store_pair_patch base s a b _ _ _ _ (outside.2.2 _ _ rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)
  · simp [Program.evalInst, execInstWithSvc, patch] <;> first | rfl | (split <;> rfl)

private theorem observed_pc (s : State) (i : Instr) : (observe s i).pc = s.pc := by
  unfold observe
  split <;> rfl

private theorem observed_instruction (s : State) (i : Instr) : (observe s i).instruction = i := by
  unfold observe
  split <;> rfl

theorem Replay.peer {base stop : Addr} {s t : State} {trace : List Observation}
    (run : Replay base stop s trace t) (a : Addr) (b : BitVec 8)
    (allowed : ∀ event ∈ trace, event.instruction ∈ instructions ∧ Separate a event) :
    Replay base stop (patch s a b) trace (patch t a b) := by
  induction run with
  | done => exact .done _
  | @next state final i tail running inside decoded rest ih =>
    obtain ⟨insideImage, apart⟩ := allowed (observe state i) List.mem_cons_self
    rw [observed_instruction] at insideImage
    have fetched := fetch_patch (a := a) (b := b) decoded (by simpa only [observed_pc] using apart.1)
    have next := ih (fun e h => allowed e (List.mem_cons_of_mem _ h))
    rw [← instruction_patch base state i a b insideImage apart] at next
    have replayed : Replay base stop (patch state a b) (observe (patch state a b) i :: tail) (patch final a b) :=
      .next running inside fetched next
    rwa [observe_patch] at replayed

end Discv5.ENREndpoint.ARM64

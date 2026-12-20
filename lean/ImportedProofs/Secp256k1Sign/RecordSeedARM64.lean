import ImportedProofs.Secp256k1Sign.RecordUpdate
import ImportedProofs.Secp256k1Sign.RecordListArgsARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RLPUInt.ARM64 (Entry ImageLoaded output code continuation)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

structure SeedGrant (l : LinkLayout) (base state work : Address) (s : State) : Prop
    extends LoopGrant l base state work s.mem where
  running : s.status = .Running
  sequenceCode : ImageLoaded s.pc s.mem
  codeValid : (code s).Valid
  disjointCode : (code s).Disjoint ⟨work,2112⟩
  alignedReturn : (continuation s).toNat % 4 = 0
  outside : ¬ (code s).Contains (continuation s)
  returnExec : s.mem.canExec (continuation s) 4 = true

variable {l : LinkLayout} {base state work : Address} {s t : State} {x : Input} {sk : Vector UInt8 32}

theorem SeedGrant.entry (g : SeedGrant l base state work s) (dst : (output s).base = work)
    (sp : s.sp = work) : Entry s := by
  have limit : (output s).size ≤ 9 := RLPUInt.reference_bound _
  have room := g.workValid
  have narrow : ∀ q, (output s).Contains q → (⟨work,2112⟩ : Region).Contains q := by
    intro q hit
    simp only [Region.Contains,dst] at hit ⊢
    omega
  have close : (output s).base.toNat + (output s).size < 2^64 := by rw [dst];omega
  exact ⟨g.running,g.sequenceCode,Nat.le_of_lt close,close,g.codeValid,
    fun q hit h => g.disjointCode q hit (narrow _ h),
    fun j fit => g.writable _ (narrow _ (offset_in (Nat.le_of_lt close) fit)),
    sp.symm ▸ g.stackAligned,g.alignedReturn,g.outside,g.returnExec⟩

theorem seed_fields (g : SeedGrant l base state work s)
    (tableOK : StateInput s.mem state x sk) (ptr : s.readReg64 .x19 = state)
    (dst : (output s).base = work) (sp : s.sp = work)
    (seq : RLPUInt.ARM64.length s = x.seq.toBitVec) (ret : continuation s = base + 0x30)
    (word : s.mem.canRead (state + 496) 8 = true) :
    ∃ t events, EncodedSequence x s t events ∧ StateKept s.mem (beginLoop t).mem state ∧
      LocalWrite work false s.mem (beginLoop t).mem ∧
      LoopHead base state work x sk 0 (prefixBytes x 0) (beginLoop t) ∧
      LoopGrant l base state work (beginLoop t).mem := by
  obtain ⟨t,events,run⟩ := encode_sequence (g.entry dst sp) seq
  have lim : (prefixBytes x 0).length ≤ 9 := by rw [prefix_zero];exact RLPUInt.reference_bound _
  have writes : t.mem = s.mem.writeBytes (work + BitVec.ofNat 64 0) (prefixBytes x 0) := by
    rw [run.memory,dst,BitVec.add_zero]
  have kept := g.toSpace.kept s.mem 0 (prefixBytes x 0) (by omega)
  have grant := g.toLoopGrant.write 0 (prefixBytes x 0) (by omega)
  rw [← writes] at kept grant
  have reg : t.readReg64 .x19 = state := (run.restored.2.2.2.registers 19#5 (by decide)).trans ptr
  have read : t.mem.canRead (state + 496) 8 = true := by
    rw [writes]
    suffices ∀ (n : Memory) (atPtr : Address) (ys : Bytes), n.canRead (state + 496) 8 = true →
        (n.writeBytes atPtr ys).canRead (state + 496) 8 = true from this _ _ _ word
    intro n atPtr ys
    induction ys generalizing n atPtr with
    | nil => exact id
    | cons b ys ih => exact fun ok => ih _ _ (canRead_write8 n atPtr b _ _ ok)
  have head := begin_head (run.restored.1.trans ret) run.restored.2.2.1 (run.restored.2.1.trans sp)
    (tableOK.keep kept) (by rw [run.cursor,dst]) reg (run.project dst) read
  have same : (beginLoop t).mem = t.mem := by
    have p := table_effect t (reg.symm ▸ read)
    rw [beginLoop,Crypto.Poly1305.ARM64.run_append]
    generalize eq : runDecoded table t = v at *
    simp only [runDecoded,execInstWithSvc]
    split_ifs <;> exact p.2.2.2.1
  have touched : LocalWrite work false s.mem (beginLoop t).mem := by
    rw [same,writes]
    exact local_write _ _ _ _ _ (by omega)
  exact ⟨t,events,run,by rw [same];exact kept,touched,head,by rw [same];exact grant⟩

end Discv5.RecordBuild.ARM64

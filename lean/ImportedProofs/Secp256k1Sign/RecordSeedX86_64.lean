import ImportedProofs.Secp256k1Sign.RecordUpdate
import ImportedProofs.Secp256k1Sign.RecordListArgsX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Region)
open Discv5.RLPUInt.X86_64 (Entry Authority code output continuation returnSlot ImageLoaded)

set_option maxRecDepth 34000
set_option maxHeartbeats 2000000

structure SeedGrant (a : Authority) (base state work : Val) (s : Cpu) : Prop extends Space state work where
  live : s.ms = none
  loaded : ImageLoaded s.rip s.mem
  valid : (code s).Valid
  retValid : (returnSlot s).Valid
  apart : (code s).Disjoint ⟨work,2112⟩
  offStack : (returnSlot s).Disjoint ⟨work,2112⟩
  aligned : s.regs.rsp.toNat % 16 = 8
  clear : s.flags.df = false
  spOK : canonical work = true
  codeOK : ∀ j < 63, canonical (s.rip + BitVec.ofNat 64 j) = true
  targetOK : canonical (continuation s) = true
  exec : ∀ q, (code s).Contains q → a.executable q
  writable : ∀ q, (⟨work,2112⟩ : Region).Contains q → a.writable q
  stackRead : ∀ q, (returnSlot s).Contains q → a.readable q
  outside : ¬ (code s).Contains (continuation s)
  returnExec : a.executable (continuation s)
  byteValid : (byteCode base).Valid
  separate : (byteCode base).Disjoint ⟨work,2112⟩
  bytes : RLPBytes.X86_64.ImageLoaded (bytePC base) s.mem

variable {a : Authority} {base state work : Val} {s : Cpu} {x : Input} {sk : Vector UInt8 32}

theorem SeedGrant.entry (g : SeedGrant a base state work s) (dst : s.regs.rdi = work)
    (sp : s.regs.rsp + 8#64 = work) : Entry a s := by
  have limit : (output s).size ≤ 9 := RLPUInt.reference_bound _
  have ptr : (output s).base = work := dst
  have room := g.workValid
  have narrow : ∀ q, (output s).Contains q → (⟨work,2112⟩ : Region).Contains q := by
    intro q hit
    simp only [Region.Contains,ptr] at hit ⊢
    omega
  have close : (output s).base.toNat + (output s).size < 2^64 := by rw [ptr];omega
  exact ⟨g.live,g.loaded,g.valid,Nat.le_of_lt close,close,g.retValid,
    fun q hit h => g.apart q hit (narrow _ h),fun q hit h => g.offStack q hit (narrow _ h),
    g.aligned,g.clear,sp.symm ▸ g.spOK,g.codeOK 13 (by decide),g.codeOK 30 (by decide),
    g.codeOK 62 (by decide),g.targetOK,g.exec,fun q hit => g.writable q (narrow _ hit),
    g.stackRead,g.outside,g.returnExec⟩

theorem seed_fields (g : SeedGrant a base state work s) (tableOK : StateInput (byteView s.mem) state x sk)
    (ptr : s.regs.rbx = state) (dst : s.regs.rdi = work) (sp : s.regs.rsp + 8#64 = work)
    (seq : s.regs.rsi = x.seq.toBitVec) (ret : continuation s = base + 32) :
    ∃ t events, EncodedSequence a x s t events ∧
      StateKept (byteView s.mem) (byteView (step initIndex t).mem) state ∧
      LocalWrite work true (byteView s.mem) (byteView (step initIndex t).mem) ∧
      Head base state work x sk 0 (base + 35) (prefixBytes x 0) (step initIndex t) := by
  obtain ⟨t,events,run⟩ := encode_sequence (g.entry dst sp) seq
  have lim : (prefixBytes x 0).length ≤ 9 := by rw [prefix_zero];exact RLPUInt.reference_bound _
  have atWork : (output s).base = work := dst
  have kept : StateKept (byteView s.mem) (byteView t.mem) state := by
    rw [run.memory,write_projection,atWork]
    simpa only [BitVec.add_zero] using g.toSpace.kept (byteView s.mem) 0 (prefixBytes x 0) (by omega)
  have off : ∀ q, (byteCode base).Contains q → t.mem.read q = s.mem.read q := by
    intro q hit
    apply run.frame
    intro inside
    apply g.separate q hit
    have small : (output s).size ≤ 9 := RLPUInt.reference_bound _
    simp only [Region.Contains,atWork] at inside ⊢
    omega
  have df : t.flags.df = s.flags.df :=
    congrArg (a₁ := RLPUInt.X86_64.protectedState t) (a₂ := RLPUInt.X86_64.protectedState s) (fun c : Cpu => c.flags.df) run.restored.2.2.2.symm
  have reg : t.regs.rbx = s.regs.rbx :=
    congrArg (a₁ := RLPUInt.X86_64.protectedState t) (a₂ := RLPUInt.X86_64.protectedState s) (fun c : Cpu => c.regs.rbx) run.restored.2.2.2.symm
  obtain ⟨stable,pc,index⟩ := index_effect run.restored.2.2.1
  have touched : LocalWrite work true (byteView s.mem) (byteView (step initIndex t).mem) := by
    rw [stable.memory,run.memory,write_projection,atWork]
    simpa only [BitVec.add_zero] using local_write (byteView s.mem) work true 0 (prefixBytes x 0) (by omega)
  refine ⟨t,events,run,by rw [stable.memory];exact kept,touched,?_,stable.live,?_,stable.stack.trans (run.restored.2.1.trans sp),
    stable.direction.trans (df.trans g.clear),?_,stable.cursor.trans (run.cursor.trans ?_),
    stable.stateReg.trans (reg.trans ptr),index,?_⟩
  · rw [pc,run.restored.1,ret,BitVec.add_assoc];rfl
  · rw [stable.memory];exact keep_image g.bytes off g.byteValid
  · rw [stable.memory];exact tableOK.keep kept
  · rw [atWork]
  · rw [stable.memory];exact run.project atWork

end Discv5.RecordBuild.X86_64

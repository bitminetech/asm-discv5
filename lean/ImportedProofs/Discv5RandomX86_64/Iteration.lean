import ImportedProofs.Discv5RandomX86_64.Transfer
import ImportedProofs.Discv5RandomX86_64.PrepareTrace
import ImportedProofs.Discv5RandomX86_64.Digest
import ImportedProofs.Discv5RandomX86_64.RestoreTrace

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (locals privateStack geometry originalReturn)
open Discv5.Copy.X86_64 (copyBytes readBytes writeBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
attribute [local irreducible] Mem.readSize Mem.writeSize

def iterationPrefix (base sha origState frame : Val) :=
  tests.map (Site.event base) ++ (stageSites frame origState).map (Site.event base) ++
    [(callSite base sha frame).event base]

structure Iteration (base sha : Val) (d : UInt32) (authority : Authority)
    (orig s digest next : Cpu) (consumed : Nat) (events : List Event) : Prop where
  prefixPath : Path base d s
      (iterationPrefix base sha (orig.regs.get .rdi) (locals orig)) (childEntry base sha (testResult s))
  prefixAudit : Audited (scope base sha orig)
      (iterationPrefix base sha (orig.regs.get .rdi) (locals orig))
  child : NativeSerial sha (childEntry base sha (testResult s)) digest
      (message (testResult s)) 64 authority events
  childAudit : Audited (scope base sha orig) events
  suffixPath : Path base d digest (transferTrace base digest) next
  suffixAudit : Audited (scope base sha orig) (transferTrace base digest)
  progress : LoopAt base orig next (consumed + chunk s)
  readDigest : ∀ i < 32, digest.mem.read (stack digest + 64#64 + BitVec.ofNat 64 i) =
      ((Reference.block (sourceKey s) (counterWord s)).get! i).toBitVec
  exactCopy : next.mem = writeBytes digest.mem (s.regs.get .rbp)
      (readBytes digest.mem (stack digest + 64#64) (chunk s))
  frame : ∀ p, ¬(scope base sha orig).exclusive p → next.mem.read p = s.mem.read p

theorem iteration_exists {base sha d authority orig s consumed}
    (entry : Entry base sha d orig authority) (loop : LoopAt base orig s consumed)
    (positive : s.regs.get .r12 ≠ 0) (loaded : Loaded base d s.mem)
    (shaLoaded : ImageLoaded sha s.mem) :
    ∃ digest next events, Iteration base sha d authority orig s digest next consumed events := by
  have target : canonical (s.rip + 145#64) = true := by
    rw [loop.pc,BitVec.add_assoc]
    exact public_pc entry 168 (by decide)
  have testedAt := test_result s loop.live target
  simp only [if_neg positive] at testedAt
  let t := testResult s
  have tLive : t.ms = none := by rw [show t = _ from testedAt]; exact loop.live
  have tDF : t.flags.df = false := by rw [show t = _ from testedAt]; exact loop.forward
  have tRegs : t.regs = s.regs := by rw [show t = _ from testedAt]; rfl
  have tMem : t.mem = s.mem := by rw [show t = _ from testedAt]; rfl
  have tSP : stack t = locals orig := by unfold stack; rw [tRegs]; exact loop.stackAt
  have tState : t.regs.get .rbx = orig.regs.get .rdi := by rw [tRegs]; exact loop.statePtr
  have tPC : t.rip = base + 32#64 := by
    rw [show t = _ from testedAt]
    change s.rip + 9#64 = _
    rw [loop.pc,BitVec.add_assoc]; rfl
  have tLoaded : Loaded base d t.mem := tMem.symm ▸ loaded
  have tSha : ImageLoaded sha t.mem := tMem.symm ▸ shaLoaded
  obtain ⟨testPath,testOwn⟩ := tests_path entry loop.live loop.forward loop.pc loaded
  obtain ⟨stagePath,stageOwn⟩ := stage_path entry tLive tDF tPC tSP tState tLoaded
  have preparedLoaded := wrapper_still_loaded entry tLoaded (stagePath.frame stageOwn)
  obtain ⟨callPath,callOwn⟩ := call_linked entry tLive tDF tPC tSP preparedLoaded
  obtain ⟨digest,events,native⟩ := native_sha entry tLive tSP tState tSha
  have nativeOwn := sha_grants entry tLive tSP native
  have prefixPath := (testPath.append stagePath).append callPath
  have prefixOwn := audited_append (audited_append testOwn stageOwn) (audited_cons (rest := []) callOwn (by simp [Audited]))
  have shaFrame (p : Val) (h : ¬(scope base sha orig).exclusive p) :
      digest.mem.read p = s.mem.read p := by
    exact (sha_memory entry tLive tSP native.result p (fun h' => h (Or.inl h'))).trans
      (prefixPath.frame prefixOwn p h)
  have digestLoaded := wrapper_still_loaded entry loaded shaFrame
  obtain ⟨dLive,dPC,dSP,dState,dDst,dSize,_⟩ := sha_regs tLive native.result
  have digestSP := dSP.trans tSP
  have digestState := dState.trans tState
  have digestDst : digest.regs.get .rbp = (output orig).base + BitVec.ofNat 64 consumed := by
    rw [dDst,tRegs,loop.dst]
  have digestSize : (digest.regs.get .r12).toNat + consumed = (output orig).bytes := by
    rw [dSize,tRegs,loop.left]
  have digestDF := (sha_forward tLive native).trans tDF
  obtain ⟨suffix,suffixOwn,progress⟩ :=
    transfer_done entry dLive digestDF dPC digestSP digestState digestDst digestSize digestLoaded
  have chunks : chunk digest = chunk s := by simp [chunk,dSize,tRegs]
  refine ⟨digest,advanced base digest,events,prefixPath,prefixOwn,native,nativeOwn,suffix,suffixOwn,?_,?_,?_,?_⟩
  · simpa only [chunks] using progress
  · intro i hi
    have keyed : sourceKey t = sourceKey s := by unfold sourceKey key; rw [tRegs,tMem]
    have counted : counterWord t = counterWord s := by unfold counterWord counter; rw [tRegs,tMem]
    simpa only [← dSP,keyed,counted] using sha_digest_byte tLive native.result i hi
  · obtain ⟨readyLive,_,readyMemory,_,_,_,readyDst,readySrc,_⟩ := clamped_state digest dLive
    have atBack : canonical ((base + 160#64) - 137#64) = true := by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact public_pc entry 23 (by decide)
    unfold advanced
    rw [back_result {(copied (clamped digest) (chunk digest)) with rip := base + 160#64} readyLive atBack]
    change writeBytes (clamped digest).mem ((clamped digest).regs.get .rdi)
      (readBytes (clamped digest).mem ((clamped digest).regs.get .rsi) (chunk digest)) = _
    rw [readyMemory,readyDst,readySrc,chunks,dDst,tRegs]
  · intro p h
    exact (suffix.frame suffixOwn p h).trans (shaFrame p h)

end Discv5.Random.X86_64

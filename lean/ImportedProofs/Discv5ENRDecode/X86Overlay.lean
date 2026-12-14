import ImportedProofs.Discv5ENRDecode.X86ZeroCall
import ImportedProofs.Discv5ENRDecode.X86Copied
import Proofs.Discv5IDVerifyX86CopyReplay

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem borrowed_word {m actual : Mem} (address : Val) (n : Nat)
    (agree : ∀ i < n, actual.read (address + BitVec.ofNat 64 i) = m.read (address + BitVec.ofNat 64 i)) :
    actual.readN address n = m.readN address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have head : actual.read address = m.read address := by simpa using agree 0 (by omega)
    have tail := ih (address + 1#64) (fun i within => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact agree (1 + i) (by omega))
    simp only [Mem.readN, head]
    exact congrArg (fun v : Val => (v <<< 8) ||| (m.read address).setWidth 64) tail

def Matched (outer : BorrowScope) (serial actual : Cpu) : Prop :=
  actual = {serial with mem := actual.mem} ∧ KeepsBorrowed outer serial.mem.read actual.mem.read

theorem borrowed_return {s : Cpu} {outer : BorrowScope} {actual : Mem}
    (live : s.ms = none)
    (reads : ∀ i < 8, outer.protected (s.regs.rsp + BitVec.ofNat 64 i))
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    Matched outer (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ {s with mem := actual}) := by
  have actualLive : ({s with mem := actual} : Cpu).ms = none := live
  unfold Matched
  have word : actual.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    borrowed_word _ _ (fun i within => agree _ (reads i within))
  by_cases allowed : canonical (s.mem.readSize .q s.regs.rsp) = true
  · have actualAllowed : canonical (actual.readSize .q s.regs.rsp) = true := by rwa [word]
    rw [step_ret_taken live allowed, step_ret_taken actualLive actualAllowed]
    have same : ({s with mem := actual} : Cpu).readMem .q (s.regs.get .rsp) =
        s.readMem .q (s.regs.get .rsp) := word
    rw [same]
    exact ⟨rfl, agree⟩
  · have bad : canonical (s.mem.readSize .q s.regs.rsp) = false := by simpa using allowed
    have actualBad : canonical (actual.readSize .q s.regs.rsp) = false := word.symm ▸ bad
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Regs.get, bad, actualBad, Cpu.halt]
    exact agree

theorem write_borrowed {m actual : Mem} {outer : BorrowScope}
    (agree : KeepsBorrowed outer m.read actual.read) (addr : Val) (byte : BitVec 8) :
    KeepsBorrowed outer (m.write addr byte).read (actual.write addr byte).read := by
  intro p held
  by_cases atOutput : p = addr
  · subst p; simp
  · simpa only [Mem.read_write_ne _ _ _ _ atOutput] using agree p held

open Discv5.IDVerify.X86_64 (CopySchedule)
open private Discv5.IDVerify.X86_64.copy_replay_agreement from Proofs.Discv5IDVerifyX86CopyReplay

theorem copy_schedule {outer : BorrowScope} {s t : Cpu} {a : Authority}
    {obs : List Discv5.Copy.X86_64.Observation}
    (grant : ScopedAuthority outer a)
    (entry : Discv5.Copy.X86_64.Entry (copyGrants a) s)
    (run : Discv5.Copy.X86_64.Completed s t obs)
    (access : ∀ op ∈ obs, Discv5.Copy.X86_64.Granted (copyGrants a) s op)
    (env : Environment outer) (tick : Nat) (actual : Mem)
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    ∃ final : Mem, CopySchedule env s.rip (Discv5.Copy.X86_64.continuation s) tick
      {s with mem := actual} obs {t with mem := final} ∧ KeepsBorrowed outer t.mem.read final.read := by
  refine Discv5.IDVerify.X86_64.copy_replay_agreement run.1 entry.dfClear ?_ ?_ env tick actual agree
  · intro i fit
    exact grant.exec _ (entry.codeGrant _ (Discv5.Bucket.X86_64.offset_in entry.codeValid fit))
  · intro op member p n read i bound
    exact grant.read _ ((access op member).2.1 p n read i bound).2

end Discv5.ENRDecode.X86_64

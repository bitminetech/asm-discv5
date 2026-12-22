import ImportedProofs.Secp256k1Sign.StepKeyResultARM64
import Equal.Discv5OwnedKeyARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open RecordBuild.Change (window)
open OwnedKey.ARM64 (Entry Completed Access)

def keyEntry (l : LinkLayout) (base : Word) (s : State) : State :=
  (s.writeReg64 .lr (base+384)).setPC (base + BitVec.ofInt 64 (targetOffset l .ownedKey))

theorem key_call (l : LinkLayout) (base : Word) (s : State) (pc : s.pc = base+380) :
    runDecoded [branch l .ownedKey] s = keyEntry l base s := by
  rw [call_effect l .ownedKey base s pc,pc,BitVec.add_assoc]
  rfl

def keyResume (u : State) := runDecoded (keyPath (u.readReg64 .x0)) u

theorem owned_return (l : LinkLayout) (base : Word) (s u : State) (q : Word) (len : Nat)
    (key : s.readReg64 .x0 = q) (length : s.readReg64 .x1 = BitVec.ofNat 64 len)
    (fits : len < 2^64) (entry : Entry (keyEntry l base s))
    {trace : List Access} (done : Completed (keyEntry l base s) u trace) :
    let t := keyResume u
    t.pc = base + (if (Probe.owned q len).accepts s.mem.read8 then 444 else 680) ∧
    t.readReg64 .x0 = 3 ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.mem = u.mem ∧
    ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 30 →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have equal := _root_.ARM64.discv5_owned_key.equal
  have value := equal.reference _ _ _ entry done
  obtain ⟨pc,sp,regs⟩ := equal.abi _ _ _ entry done
  have same : u.readReg64 .x0 = OwnedKey.reference (window s.mem.read8 q) len := by
    change u.readReg64 .x0 = OwnedKey.reference
      (window s.mem.read8 (s.readReg64 .x0)) (s.readReg64 .x1).toNat at value
    rw [key,length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at value
    exact value
  obtain ⟨ip,err,f⟩ := key_path u base pc
  refine ⟨?_,err,f.live.trans done.2.2,f.stack.trans sp,f.memory,fun r lo hi => ?_⟩
  · rw [keyResume,ip]
    simp only [Probe.accepts,same]
    rfl
  · rw [keyResume,f.args r lo,regs r lo (by omega)]
    have lr : r ≠ 30#5 := by bv_omega
    simp [keyEntry,State.setPC,State.readReg64,State.writeReg64,RegFile.write,RegFile.read,lr]

theorem owned_terminates (s : State) (entry : Entry s) :
    ∃ u trace, Completed s u trace ∧ trace.length ≤ 600 := by
  obtain ⟨u,tr,done,bound,_⟩ := _root_.ARM64.discv5_owned_key.equal.termination s entry
  exact ⟨u,tr,done,bound⟩

end Discv5.Step.ARM64

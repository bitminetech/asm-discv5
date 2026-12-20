import ImportedProofs.Secp256k1Sign.RecordChangeRescueRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeTravelRISCV64

namespace Discv5.RecordChange.RISCV64.Recovery

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild (stateAt)

structure Failed (s t : CPU) (x : Input) (req : Request) (sk : Vector UInt8 32) : Prop where
  ip : t.pc = s.pc + 138
  stack : t.reg 2 = frameSP s
  state : root t = rootPtr s
  scratch : buffer t = tmpPtr s
  bad : Rejection x req sk (stateAt s.mem (rootPtr s))
    (window t.mem.read8 (buffer t)) (window t.mem.read8 (root t))

variable {initial s t u v : CPU} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {keep : Addr → Prop}

theorem failed_setter {ep : Bool}
    (h : Progress initial.pc ep s v x req sk (stateAt initial.mem (rootPtr initial))
      (window s.mem.read8 (tmpPtr initial)))
    (start : AfterSave initial s x req sk)
    (frame : Retained keep s.mem.read8 v.mem.read8)
    (saved : covers keep (tmpPtr initial) 1544)
    (off : ∀ q, keep q → ∀ j : Fin 8, q ≠ rootPtr initial + 104 + BitVec.ofNat 64 j.val)
    (fullTable : full x req.writes = true) :
    Failed initial (afterSetter ep v) x req sk := by
  rcases h.route start frame saved off with ⟨room,_⟩ | ⟨_,pc,_,bad⟩
  · simp [room] at fullTable
  obtain ⟨sp,_,ptr,_⟩ := h
  exact ⟨pc,sp.trans start.regs.1,ptr.root.trans start.regs.2.2.2.1,
    ptr.tmp.trans start.regs.2.2.2.2,bad⟩

theorem Failed.grant {layout : TranslatedMemory} {p : Placement} {m n : RegisterMachine} (h : Failed s t x req sk)
    (a : Loan layout p s m)
    (frame : Retained keep (virtualMemory p m) (virtualMemory p n))
    (span : covers keep (copyPC s) imageBytes.length)
    (mapped : VirtualState layout n (toRestore s.pc t))
    (ram : LinuxBoundary p n (codeRegion (copyPC s)) (dstLoan s) (srcLoan s)) :
    Grant layout p s.pc t n :=
  a.grant frame span mapped ram h.ip h.stack h.state h.scratch

theorem failed_pair {layout otherLayout : TranslatedMemory} {p : Placement} {m n : RegisterMachine}
    {key alt : Fn} (used : Nat) (eq : SameCall s u)
    (left : Failed s t x req sk) (right : Failed u v x req other)
    (a : Grant layout p s.pc t m)
    (b : Grant otherLayout p u.pc v n)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (altVal : alt.val = ofBytesBE other.toList) :
    ∃ y z tr, Restored p s.pc t m y tr ∧ Restored p u.pc v n z tr ∧
      Outcome x req sk key (stateAt s.mem (rootPtr s)) (window (virtualMemory p y) (rootPtr s)) used none ∧
      Outcome x req other alt (stateAt u.mem (rootPtr u)) (window (virtualMemory p z) (rootPtr u)) used none := by
  have stack : t.reg 2 = v.reg 2 := by
    rw [left.stack,right.stack,frameSP,frameSP,eq.stack]
  have scratch : buffer t = buffer v := by rw [left.scratch,right.scratch,tmpPtr,tmpPtr,eq.scratch]
  have rootEq : root t = root v := left.state.trans (eq.root.trans right.state.symm)
  rw [← eq.pc] at b
  obtain ⟨y,z,tr,one,two⟩ := restore_pair a b stack scratch rootEq
  rw [eq.pc] at two
  refine ⟨y,z,tr,one,two,?_,?_⟩
  · have outcome := one.finish (used := used) ordered val (fun _ _ => rfl) left.bad
    rw [left.state] at outcome
    exact outcome
  · have outcome := two.finish (used := used) ordered altVal (fun _ _ => rfl) right.bad
    rw [right.state] at outcome
    exact outcome

end Discv5.RecordChange.RISCV64.Recovery

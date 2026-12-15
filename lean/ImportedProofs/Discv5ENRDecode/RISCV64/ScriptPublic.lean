import ImportedProofs.Discv5ENRDecode.RISCV64.ParsedScan

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt)
open EthLib.Networking.Enr (Enr)
variable {s t u v a : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat} {record : Enr} {key : ByteArray}
  {groups : List (List Access)} {d : Decision} {n : Nat}

theorem action_same (regs : s.regs = t.regs) (linked : LinkedImage) (input : ByteList)
    (value : Record) (action : Action) :
    actionScript linked s input value action = actionScript linked t input value action := by
  cases action <;> simp only [actionScript, plan524, plan602, plan646, plan734, payloadStart,
    wireAddr, fieldPtr, CPU.reg, regs]

theorem secp_same (regs : s.regs = t.regs) (linked : LinkedImage) (input : ByteList)
    (key : Record) (i : Nat) :
    secpPlan linked s input key i = secpPlan linked t input key i := by
  conv_lhs => rw [secpPlan]
  conv_rhs => rw [secpPlan]
  simp only [payloadStart, wireAddr, CPU.reg, regs]
  split
  · split
    · rw [secp_same regs linked input key (i + 1)]
    · rfl
  · rfl
termination_by 9 - i

theorem step_same (regs : s.regs = t.regs) (linked : LinkedImage) (input : ByteList)
    (rows : Array Record) (i n : Nat) (prev : Option Record) :
    stepScript linked s input rows i n prev = stepScript linked t input rows i n prev := by
  cases prev <;> simp only [stepScript, setupPlan, checkPlan, preparePlan, gatePlan, plan238,
    plan254, keyOrderPlan, plan268, plan314, iterationScript, publication, pairPlan, plan334,
    listStores, plan404, plan420, plan814, fieldScript, dispatchPlan, action_same regs, selectPlan, choose2,
    from3, choose3, from4, ninePlan, secp_same regs, decidePlan, identityPlan, portPlan576, portPlan708,
    payloadStart, wireAddr, pairBase, rowBase, tableRegion, frameBase, CPU.reg, regs]

theorem walk_same (regs : s.regs = t.regs) (linked : LinkedImage) (input : ByteList)
    (rows : Array Record) (i n : Nat) (prev : Option Record) :
    walkScript linked s input rows i n prev = walkScript linked t input rows i n prev := by
  conv_lhs => rw [walkScript]
  conv_rhs => rw [walkScript]
  by_cases last : rows.size ≤ i
  · simp only [if_pos last]
  simp only [if_neg last, step_same regs]
  split
  · rw [walk_same regs linked input rows (nextIndex rows i) (n + 1) (some (recordAt rows i))]
  · rfl
termination_by rows.size - i
decreasing_by unfold nextIndex; omega

theorem parsed_same (regs : s.regs = t.regs) (linked : LinkedImage) (input : ByteList)
    (rows : Array Record) :
    parsedScript linked s input rows = parsedScript linked t input rows := by
  simp only [parsedScript, prefixPlan, rootPlan, signaturePlan, sequencePlan, plan106, plan138,
    plan152, plan164, plan172, plan186, scanScript, sequenceScript, seqPointer, plan222,
    walk_same regs, rowBase, tableRegion, frameBase, CPU.reg, regs]

end Discv5.ENRDecode.RISCV64

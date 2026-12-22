import ImportedProofs.Secp256k1Sign.StepBudgetRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

abbrev Operation := Crypto.AES128CTR.RISCV64.Op

def execute (ops : List Operation) (s : CPU) := ops.foldl (fun t i => i.step t) s

def actionSize (s : CPU) := s.mem.read64 (s.reg 21)

structure Kept (s t : CPU) : Prop where
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  node : t.reg 9 = s.reg 9
  args : ∀ r : Reg, 18 ≤ r.toNat → t.reg r = s.reg r

theorem Kept.trans {s t u : CPU} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨tu.memory.trans st.memory,tu.stack.trans st.stack,tu.node.trans st.node,
    fun r hr => (tu.args r hr).trans (st.args r hr)⟩

theorem fixed_effect (s : CPU) (base : Addr) (pc : s.pc = base+358) :
    let t := execute (fixedCode.map ordinary) s
    t.pc = base + (if actionSize s < 32792 then 530 else 374) ∧
    t.reg 5 = actionSize s ∧ t.reg 7 = 32792 ∧ t.reg 10 = 1 ∧ Kept s t := by
  change (let t := fixedCode.foldl (fun u i => i.step u) s
          t.pc = _ ∧ t.reg 5 = _ ∧ t.reg 7 = _ ∧ t.reg 10 = _ ∧ Kept s t)
  simp (config := {decide := true}) [fixedCode,actionSize,Instruction.step,Branch.taken,
    Width.load,CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  split <;> simp_all
  all_goals
    constructor
    · rfl
    · simp [CPU.reg]
    · simp [CPU.reg]
    · intro r hr
      simp [CPU.reg,Vector.getElem_set]
      split_ifs <;> first | rfl | omega

theorem slots_effect (s : CPU) (base : Addr) (pc : s.pc = base+374) :
    let t := execute slotsCode s
    t.pc = base + (if (s.reg 5 - s.reg 7) >>> 14 < s.reg 24 then 530 else 386) ∧
    t.reg 10 = s.reg 10 ∧ Kept s t := by
  let u := (s.advance 4).put 5 (s.reg 5 - s.reg 7)
  let v := (⟨.srli 5 5 14,4⟩ : Instruction).step u
  change (let t := (⟨.branch .ltu 5 24 148,4⟩ : Instruction).step v
          t.pc = _ ∧ t.reg 10 = _ ∧ Kept s t)
  simp (config := {decide := true}) [u,v,Instruction.step,Branch.taken,CPU.advance,CPU.reg,CPU.put,
    pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  split <;> simp_all
  all_goals
    constructor
    · rfl
    · simp [CPU.reg]
    · simp [CPU.reg]
    · intro r hr
      simp [CPU.reg,Vector.getElem_set]
      split_ifs <;> first | rfl | omega

def budgetPath (size : Word) :=
  if size < 32792 then fixedCode.map ordinary else fixedCode.map ordinary ++ slotsCode

theorem budget_effect (s : CPU) (base : Addr) (pc : s.pc = base+358) :
    let t := execute (budgetPath (actionSize s)) s
    t.pc = base + (if room (s.reg 24).toNat ≤ (actionSize s).toNat then 386 else 530) ∧
    t.reg 10 = 1 ∧ Kept s t := by
  have ready : room (s.reg 24).toNat ≤ (actionSize s).toNat ↔
      ¬actionSize s < 32792 ∧ ¬(actionSize s - 32792) >>> 14 < s.reg 24 := by
    rw [← combined_capacity]
    simp only [combinedCapacity,BitVec.lt_def,BitVec.le_def,Nat.not_lt]
    rfl
  obtain ⟨first,size,cost,short,k⟩ := fixed_effect s base pc
  unfold budgetPath
  split
  next bad =>
    rw [if_pos bad] at first
    exact ⟨by rw [if_neg (fun h => (ready.mp h).1 bad),first],short,k⟩
  next fixed =>
    rw [if_neg fixed] at first
    obtain ⟨last,out,f⟩ := slots_effect _ base first
    rw [size,cost,k.args 24 (by decide)] at last
    rw [show execute (fixedCode.map ordinary ++ slotsCode) s =
         execute slotsCode (execute (fixedCode.map ordinary) s) from rfl]
    refine ⟨?_,out.trans short,k.trans f⟩
    rw [last]
    split
    next bad => rw [if_neg (fun h => (ready.mp h).2 bad)]
    next good => rw [if_pos (ready.mpr ⟨fixed,good⟩)]

theorem checked_budget (s : CPU) (base : Word) (pc : s.pc = base + 358)
    {b n es} (h : Checked b 0 n es) (fit : n < 2^64) {scratch : Nat} (space : 65536 ≤ scratch)
    (counter : s.reg 24 = BitVec.ofNat 64 es.length) :
    let t := execute (budgetPath (actionSize s)) s
    t.pc = base + (if preflight scratch b n (actionSize s).toNat = .ready es then 386 else 530) ∧
      t.reg 10 = 1 ∧ Kept s t := by
  obtain ⟨out,k⟩ := budget_effect s base pc
  refine ⟨?_,k⟩
  rw [out,counter]
  simp only [ready_iff,h.counter fit,h,space,true_and]

end Discv5.Step.RISCV64

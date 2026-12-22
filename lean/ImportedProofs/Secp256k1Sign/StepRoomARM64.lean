import ImportedProofs.Secp256k1Sign.StepBudgetARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def budgetPath (size : Word) : List Instr :=
  if size < 24 then headerCode
  else if size - 24 < 32768 then headerCode ++ fixedCode
  else headerCode ++ fixedCode ++ slotsCode

theorem budget_prefix (l : LinkLayout) (size : Word) :
    ((instructions l).drop 115).take (budgetPath size).length = budgetPath size := by
  unfold budgetPath
  split
  · rfl
  · split <;> rfl

theorem budget_effect (s : State) (base : Word) (pc : s.pc = base + 460)
    (read : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true) :
    let t := runDecoded (budgetPath (actionSize s)) s
    t.pc = base + (if room (eventCount s).toNat ≤ (actionSize s).toNat then 496 else 680) ∧
      Kept (s.writeReg64 .x0 1) t := by
  have ready : room (eventCount s).toNat ≤ (actionSize s).toNat ↔
      ¬actionSize s < 24 ∧ ¬actionSize s - 24 < 32768 ∧
        ¬(actionSize s - 24 - 32768) >>> 14 < eventCount s := by
    rw [← split_capacity]
    simp only [splitCapacity,BitVec.lt_def,BitVec.le_def,Nat.not_lt]
    rfl
  obtain ⟨first,amount,k⟩ := header_effect s base pc read
  unfold budgetPath
  split
  next short =>
    rw [if_pos short] at first
    exact ⟨by rw [if_neg (fun a => (ready.mp a).1 short),first],k⟩
  next hdr =>
    rw [if_neg hdr] at first
    obtain ⟨second,left,f⟩ := fixed_effect _ base first
    rw [amount] at second left
    split
    next short =>
      rw [if_pos short] at second
      rw [run_append]
      exact ⟨by rw [if_neg (fun a => (ready.mp a).2.1 short),second],k.trans f⟩
    next fixed =>
      rw [if_neg fixed] at second
      obtain ⟨third,g⟩ := slots_effect _ base second
      have n : eventCount (runDecoded fixedCode (runDecoded headerCode s)) = eventCount s :=
        (k.trans f).args 26 (by decide)
      rw [left,n] at third
      rw [run_append,run_append]
      refine ⟨?_,(k.trans f).trans g⟩
      rw [third]
      split
      next short => rw [if_neg (fun a => (ready.mp a).2.2 short)]
      next enough => rw [if_pos (ready.mpr ⟨hdr,fixed,enough⟩)]

theorem checked_budget (s : State) (base : Word) (pc : s.pc = base + 460)
    (read : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true)
    {b n es} (h : Checked b 0 n es) (fit : n < 2^64) {scratch : Nat} (space : 65536 ≤ scratch)
    (counter : eventCount s = BitVec.ofNat 64 es.length) :
    let t := runDecoded (budgetPath (actionSize s)) s
    t.pc = base + (if preflight scratch b n (actionSize s).toNat = .ready es then 496 else 680) ∧
      Kept (s.writeReg64 .x0 1) t := by
  obtain ⟨out,k⟩ := budget_effect s base pc read
  refine ⟨?_,k⟩
  rw [out,counter]
  simp only [ready_iff,h.counter fit,h,space,true_and]

end Discv5.Step.ARM64

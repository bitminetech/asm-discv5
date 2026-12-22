import ImportedProofs.Secp256k1Sign.StepPhaseX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def budgetPath (size : Word) : List Instr :=
  if size < 24 then headerCode
  else if size - 24 < 32768 then headerCode ++ fixedCode
  else headerCode ++ fixedCode ++ slotsCode

theorem budget_effect (s : Cpu) (base : Word) (pc : s.rip = base + 491)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let t := execute (budgetPath (actionSize s)) s
    t.rip = base + (if room (eventCount s).toNat ≤ (actionSize s).toNat then 537 else 710) ∧
      Kept (initial s) t := by
  have ready : room (eventCount s).toNat ≤ (actionSize s).toNat ↔
      ¬actionSize s < 24 ∧ ¬actionSize s - 24 < 32768 ∧
        ¬(actionSize s - 24 - 32768) >>> 14 < eventCount s := by
    rw [← split_capacity]
    simp only [splitCapacity,BitVec.lt_def,BitVec.le_def,Nat.not_lt]
    rfl
  obtain ⟨first,amount,k⟩ := header_effect pc live target
  unfold budgetPath
  split
  next short =>
    rw [if_pos short] at first
    exact ⟨by rw [if_neg (fun a => (ready.mp a).1 short),first],k⟩
  next hdr =>
    rw [if_neg hdr] at first
    obtain ⟨second,left,f⟩ := fixed_effect first k.live target
    rw [amount] at second left
    split
    next short =>
      rw [if_pos short] at second
      rw [execute_append]
      exact ⟨by rw [if_neg (fun a => (ready.mp a).2.1 short),second],k.trans f⟩
    next fixed =>
      rw [if_neg fixed] at second
      obtain ⟨third,g⟩ := slots_effect second f.live target
      have n : eventCount (execute fixedCode (execute headerCode s)) = eventCount s :=
        (k.trans f).counter
      rw [left,n] at third
      rw [execute_append,execute_append]
      refine ⟨?_,(k.trans f).trans g⟩
      rw [third]
      split
      next short => rw [if_neg (fun a => (ready.mp a).2.2 short)]
      next enough => rw [if_pos (ready.mpr ⟨hdr,fixed,enough⟩)]

theorem checked_budget (s : Cpu) (base : Word) (pc : s.rip = base + 491)
    (live : s.ms = none) (target : canonical (base+710) = true)
    {b n es} (h : Checked b 0 n es) (fit : n < 2^64) {scratch : Nat} (space : 65536 ≤ scratch)
    (counter : eventCount s = BitVec.ofNat 64 es.length) :
    let t := execute (budgetPath (actionSize s)) s
    t.rip = base + (if preflight scratch b n (actionSize s).toNat = .ready es then 537 else 710) ∧
      Kept (initial s) t := by
  obtain ⟨out,k⟩ := budget_effect s base pc live target
  refine ⟨?_,k⟩
  rw [out,counter]
  simp only [ready_iff,h.counter fit,h,space,true_and]

end Discv5.Step.X86_64

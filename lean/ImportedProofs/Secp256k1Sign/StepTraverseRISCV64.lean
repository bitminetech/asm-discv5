import ImportedProofs.Secp256k1Sign.StepGrantRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

/-- The states at which the loop can request another event header. -/
inductive Reached (l : LinkLayout) (base : Word) (b : Stream) (initial : CPU) (total : Nat) :
    CPU → Nat → Nat → Prop where
  | start : Reached l base b initial total initial 0 total
  | step {s p n k u} (earlier : Reached l base b initial total s p n)
      (run : more l base b s p n k u) : Reached l base b initial total u (p+k) (n-k)

variable {P : Word → Prop} {l : LinkLayout} {base : Word} {b : Stream} {initial : CPU} {total : Nat}

structure ScanGrant (P : Word → Prop) (l : LinkLayout) (base : Word) (b : Stream) (initial : CPU) (total : Nat) :
    Prop where
  round : ∀ {s p n}, Reached l base b initial total s p n → RoundGrant P l base b s p n

theorem Reached.valid {s : CPU} {p n : Nat} (h : Reached l base b initial total s p n)
    (start : inScan base b initial 0 total) : inScan base b s p n := by
  induction h with
  | start => exact start
  | step _ run ih => exact (more_result ih run).2.2.1

theorem ScanGrant.traverse (g : ScanGrant P l base b initial total)
    (start : inScan base b initial 0 total) {s p n}
    (h : Reached l base b initial total s p n) :
    ∃ t visits, Traversal (halt l base b) (more l base b) s p n t visits ∧ ScanFrame P s t := by
  induction n using Nat.strongRecOn generalizing s p with
  | ind n ih =>
    have atLoop := h.valid start
    obtain ⟨u,round,f⟩ := (g.round h).run atLoop
    by_cases pc : u.pc = base+348
    · have res := (round.result atLoop).2
      cases choice : head b p n with
      | done =>
        rw [choice] at res
        have endPC := res.1
        bv_omega
      | malformed =>
        rw [choice] at res
        have endPC := res.1
        bv_omega
      | item size kind =>
        rw [choice] at res
        have room := res.1.fits
        have least := res.1.enough
        have run : more l base b s p n size.toNat (execute (nextCode.map ordinary) u) :=
          .advance round choice pc
        have adv := next_effect u base pc
        obtain ⟨last,k,rest,saved⟩ := ih (n-size.toNat) (by omega) (h.step run)
        exact ⟨last,k+1,.next run rest, (f.trans (adv.scan_frame P)).trans saved⟩
    · exact ⟨u,1,.finish ⟨round,pc⟩,f⟩

theorem ScanGrant.scan (g : ScanGrant P l base b initial total)
    (start : inScan base b initial 0 total) (zero : counter initial = 0) :
    ∃ t visits, Traversal (halt l base b) (more l base b) initial 0 total t visits ∧
      ScanFrame P initial t ∧ visits ≤ total/16+1 ∧
      match Step.scan b 0 total with
      | none => failed base t
      | some es => complete base t ∧ counter t = es.length ∧ visits = es.length+1 := by
  obtain ⟨t,k,path,saved⟩ := g.traverse start .start
  obtain ⟨bound,post⟩ := scan_result path start
  rw [zero] at post
  exact ⟨t,k,path,saved,bound,by simpa only [Nat.zero_add] using post⟩

end Discv5.Step.RISCV64

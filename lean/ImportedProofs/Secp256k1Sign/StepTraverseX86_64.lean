import ImportedProofs.Secp256k1Sign.StepGrantX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

/-- The states at which the loop can request another event header. -/
inductive Reached (l : LinkLayout) (base : Word) (b : Stream) (initial : Cpu) (total : Nat) :
    Cpu → Nat → Nat → Prop where
  | start : Reached l base b initial total initial 0 total
  | step {s p n k u} (earlier : Reached l base b initial total s p n)
      (run : more l base b s p n k u) : Reached l base b initial total u (p+k) (n-k)

variable {P : Word → Prop} {l : LinkLayout} {base : Word} {b : Stream} {initial : Cpu} {total : Nat}

structure ScanGrant (P : Word → Prop) (l : LinkLayout) (base : Word) (b : Stream) (initial : Cpu) (total : Nat) :
    Prop where
  round : ∀ {s p n}, Reached l base b initial total s p n → RoundGrant P l base b s p n
  next : ∀ {s p n t}, Reached l base b initial total s p n → Round l base b s p n t →
    t.rip = base+478 → t.ms = none ∧ canonical (base+77) = true ∧ separated t n ∧
    ∀ a, P a → ∀ i < 8, a ≠ t.regs.rsp+8+BitVec.ofNat 64 i

theorem Reached.valid {s : Cpu} {p n : Nat} (h : Reached l base b initial total s p n)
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
    by_cases pc : u.rip = base+478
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
        obtain ⟨live,back,apart,sep⟩ := g.next h round pc
        have run : more l base b s p n size.toNat (execute nextCode u) :=
          .advance round choice pc live back apart
        have adv := next_effect u base pc live back
        obtain ⟨last,k,rest,saved⟩ := ih (n-size.toNat) (by omega) (h.step run)
        exact ⟨last,k+1,.next run rest, (f.trans (adv.scan_frame P sep)).trans saved⟩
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

end Discv5.Step.X86_64

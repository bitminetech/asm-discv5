import ImportedProofs.Secp256k1Sign.StepCursorAccessX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {initial v : Cpu} {total : Nat} {xs : List Checkpoint}

inductive CheckedWalk (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (b : Stream) :
    Cpu → Nat → Nat → Cpu → List Checkpoint → Prop where
  | last {s p n t} (stop : halt l base b s p n t)
      (round : CheckedRound l A base b s p n t) :
      CheckedWalk l A base b s p n t [checkpoint s b p n t.rip]
  | next {s p n size kind u v rest} (round : CheckedRound l A base b s p n u)
      (tag : head b p n = .item size kind) (pc : u.rip = base+478)
      (advance : VerifiedBlock l A base u nextCode (execute nextCode u))
      (tail : CheckedWalk l A base b (execute nextCode u) (p+size.toNat) (n-size.toNat) v rest) :
      CheckedWalk l A base b s p n v (checkpoint s b p n (base+478) :: rest)

theorem Validation.authorized (h : Validation l A.executable base b s p n t xs)
    (g : CursorAccess l A base b initial total) (sep : ∀ q, A.executable q → ¬ A.writable q)
    (reached : Reached l base b initial total s p n) :
    CheckedWalk l A base b s p n t xs ∧ DataGrants A (capacityOps base t) t := by
  induction h with
  | last done =>
    exact ⟨.last done.1 (g.round sep reached done.2),g.finish reached done.1⟩
  | more step _ ih =>
    cases step with
    | advance h tag pc live back apart round jump =>
      obtain ⟨tail,grant⟩ := ih (.step reached (.advance h tag pc live back apart))
      exact ⟨.next (g.round sep reached round) tag pc
        ⟨jump,(jump.replay A rfl sep (g.advance reached h pc)).1⟩ tail,grant⟩

def ScanPermission (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s : Cpu) (i : Input) :=
  65536 ≤ i.scratch →
    CursorAccess l A base i.events (scanning s) i.count

def CheckedScan (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s t : Cpu) (i : Input) (xs : List Checkpoint) :=
  (∃ tr, Replay A s (prepare ++ scratchTest) tr (testedScratch s)) ∧
  if i.scratch < 65536 then t = testedScratch s ∧ xs = []
  else
    (∃ tr, Replay A (testedScratch s) rangeCode tr (scanning s)) ∧
    ∃ u, CheckedWalk l A base i.events (scanning s) 0 i.count u xs ∧
      VerifiedBlock l A base u (capacityOps base u) t

theorem Inspection.authorized {K L : Word → Prop} (h : Inspection l A base s t i xs)
    (a : Permit P L K l A base s i) (survey : Survey P l A base s t i)
    (perm : ScanPermission l A base s i) :
    CheckedScan l A base s t i xs := by
  obtain ⟨entry,path⟩ := survey.run
  have size := a.survey.size
  unfold scratchBytes at size
  rw [size] at path
  refine ⟨entry,?_⟩
  unfold Inspection at h
  split at h
  next small => rw [if_pos small]; exact h
  next room =>
    rw [if_neg room] at path ⊢
    have g := perm (Nat.le_of_not_lt room)
    obtain ⟨_,_,u,walk,last,_⟩ := h
    obtain ⟨trace,data⟩ := walk.authorized g a.entry.sep .start
    exact ⟨path.1,u,trace,⟨last,(last.replay A rfl a.entry.sep data).1⟩⟩

end Discv5.Step.X86_64

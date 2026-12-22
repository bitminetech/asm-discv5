import ImportedProofs.Secp256k1Sign.StepCursorAccessRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {initial v : CPU} {total : Nat} {xs : List Checkpoint}

inductive CheckedWalk (l : LinkLayout) (base : Word) (b : Stream) :
    CPU → Nat → Nat → CPU → List Checkpoint → Prop where
  | last {s p n t} (stop : halt l base b s p n t)
      (round : CheckedRound l base b s p n t) :
      CheckedWalk l base b s p n t [checkpoint s b p n t.pc]
  | next {s p n size kind u v rest} (round : CheckedRound l base b s p n u)
      (tag : head b p n = .item size kind) (pc : u.pc = base+348)
      (advance : VerifiedBlock l base u (nextCode.map ordinary) (execute (nextCode.map ordinary) u))
      (tail : CheckedWalk l base b (execute (nextCode.map ordinary) u) (p+size.toNat) (n-size.toNat) v rest) :
      CheckedWalk l base b s p n v (checkpoint s b p n (base+348) :: rest)

theorem Validation.authorized (h : Validation l base b s p n t xs)
    (g : CursorAccess l base b initial total)
    (reached : Reached l base b initial total s p n) :
    CheckedWalk l base b s p n t xs ∧ Ready (capacityOps base t) t := by
  induction h with
  | last done =>
    exact ⟨.last done.1 (g.round reached done.2),g.finish reached done.1⟩
  | more step _ ih =>
    cases step with
    | advance h tag pc round jump =>
      obtain ⟨tail,grant⟩ := ih (.step reached (.advance h tag pc))
      exact ⟨.next (g.round reached round) tag pc
        ⟨jump,(jump.replay (g.advance reached h pc)).1⟩ tail,grant⟩

def ScanPermission (l : LinkLayout) (base : Word) (s : CPU) (i : Input) :=
  65536 ≤ i.scratch →
    Ready (rangeCode.map ordinary) (testedScratch s) ∧
    CursorAccess l base i.events (scanning s) i.count

def CheckedScan (l : LinkLayout) (base : Word) (s t : CPU) (i : Input) (xs : List Checkpoint) :=
  VerifiedBlock l base s (prepare.map ordinary) (opened s) ∧
  VerifiedBlock l base (opened s) (scratchTest.map ordinary) (testedScratch s) ∧
  if i.scratch < 65536 then t = testedScratch s ∧ xs = []
  else
    VerifiedBlock l base (testedScratch s) (rangeCode.map ordinary) (scanning s) ∧
    ∃ u, CheckedWalk l base i.events (scanning s) 0 i.count u xs ∧
      VerifiedBlock l base u (capacityOps base u) t

theorem Inspection.authorized {K L : Word → Prop} (h : Inspection l base s t i xs)
    (a : Permit P L K l base s i) (survey : Survey P l base s t i)
    (perm : ScanPermission l base s i) :
    CheckedScan l base s t i xs := by
  obtain ⟨entry,test,path⟩ := survey.run
  have size := a.survey.size
  unfold scratchBytes at size
  rw [size] at path
  refine ⟨⟨entry,(entry.replay a.entry.frame).1⟩,
    ⟨test,(test.replay a.entry.scratch).1⟩,?_⟩
  unfold Inspection at h
  split at h
  next small => rw [if_pos small]; exact h
  next room =>
    rw [if_neg room] at path ⊢
    obtain ⟨range,g⟩ := perm (Nat.le_of_not_lt room)
    obtain ⟨_,_,u,walk,last,_⟩ := h
    obtain ⟨trace,data⟩ := walk.authorized g .start
    exact ⟨⟨path.1,(path.1.replay range).1⟩,u,trace,⟨last,(last.replay data).1⟩⟩

end Discv5.Step.RISCV64

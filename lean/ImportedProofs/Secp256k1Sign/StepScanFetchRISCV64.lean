import ImportedProofs.Secp256k1Sign.StepKeyFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000


open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordChange.RISCV64 (projection)

variable {l : LinkLayout} {base : Word} {s t initial : CPU} {P : Word → Prop}
  {b : Stream} {p n total visits : Nat}

theorem Installed.unchanged (h : Installed l base s) (mem : t.mem = s.mem) : Installed l base t :=
  h.retained (fun _ => by rw [mem]) (fun _ _ => by rw [mem])

structure RoundRun (l : LinkLayout) (base : Word) (b : Stream) (s : CPU) (p n : Nat) (t : CPU) : Prop where
  visit : Run l base s (visitPath s b p n) (execute (visitPath s b p n) s)
  tail : ResumeRun l base n (execute (visitPath s b p n) s) t

theorem RoundGrant.fetch (g : RoundGrant P l base b s p n) (start : inScan base b s p n)
    (text : covers P base (bytes l).length) (code : Installed l base s) :
    ∃ t, Round l base b s p n t ∧ RoundRun l base b s p n t ∧ ScanFrame P s t ∧ Installed l base t := by
  let t := execute (visitPath s b p n) s
  have f : Frame s t := (visit s base start.1 start.2.toPending).1
  have visited : Run l base s (visitPath s b p n) t :=
    ⟨code,visit_fragment l s base start.1 start.2.toPending,rfl⟩
  have loaded := code.unchanged f.memory
  by_cases pc : t.pc = base+300
  · obtain ⟨out,resume,path,kept,final⟩ := (g.child pc).fetch pc text loaded
    exact ⟨out,⟨resume⟩,⟨visited,path⟩,(f.scan_frame P).trans kept,final⟩
  · exact ⟨t,⟨.skip pc⟩,⟨visited,.skip pc⟩,f.scan_frame P,loaded⟩

def stopped (l : LinkLayout) (base : Word) (b : Stream) (s : CPU) (p n : Nat) (t : CPU) :=
  halt l base b s p n t ∧ RoundRun l base b s p n t

inductive continued (l : LinkLayout) (base : Word) (b : Stream) (s : CPU) (p n : Nat) :
    Nat → CPU → Prop where
  | advance {u size kind} (h : Round l base b s p n u) (tag : head b p n = .item size kind)
      (pc : u.pc = base+348) (run : RoundRun l base b s p n u)
      (jump : Run l base u (nextCode.map ordinary) (execute (nextCode.map ordinary) u)) :
      continued l base b s p n size.toNat (execute (nextCode.map ordinary) u)

theorem ScanGrant.fetch (g : ScanGrant P l base b initial total)
    (start : inScan base b initial 0 total) {s p n}
    (h : Reached l base b initial total s p n)
    (text : covers P base (bytes l).length) (code : Installed l base s) :
    ∃ t visits, Traversal (halt l base b) (more l base b) s p n t visits ∧
      Traversal (stopped l base b) (continued l base b) s p n t visits ∧
      ScanFrame P s t ∧ Installed l base t := by
  induction n using Nat.strongRecOn generalizing s p with
  | ind n ih =>
    have atLoop := h.valid start
    obtain ⟨u,round,visited,f,loaded⟩ := (g.round h).fetch atLoop text code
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
        have jump : Run l base u (nextCode.map ordinary) (execute (nextCode.map ordinary) u) :=
          ⟨loaded,.atIndex l 112 348 _ rfl ⟨fun _ => rfl,⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩⟩ pc,rfl⟩
        have image := loaded.unchanged adv.memory
        obtain ⟨last,k,rest,moreRuns,saved,out⟩ := ih (n-size.toNat) (by omega) (h.step run) image
        exact ⟨last,k+1,.next run rest,.next (.advance round choice pc visited jump) moreRuns,
          (f.trans (adv.scan_frame P)).trans saved,out⟩
    · exact ⟨u,1,.finish ⟨round,pc⟩,.finish ⟨⟨round,pc⟩,visited⟩,f,loaded⟩

end Discv5.Step.RISCV64

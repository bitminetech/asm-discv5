import ImportedProofs.Secp256k1Sign.InitGateCheckRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

variable {z : StageStates} {tr : FrontTrace} {ts : TableTrace} {sig : SignTrace}

def committedCallees (tr : FrontTrace) (ts : TableTrace) (sig : SignTrace)
    (cp : CopyTrace) (zr : ZeroTrace) : Callees :=
  (signCallees tr ts sig ++ [.copy cp]) ++ [.zero zr]

theorem published_history (q : Boot g label a) (z : StageStates) (u v last : CPU)
    (routeEq : route a = .published) :
    history (journey q.cpu a z u v last) a = publishedHistory q z u v ++ [(.exit,last)] := by
  have suffix : statesOf (journey q.cpu a z u v last) publication =
      statesOf (tailAt (afterBuild z.sign) u v last) publication := by
    apply List.map_congr_left
    intro b hb
    obtain ⟨key,mid,_⟩ := publication_excludes b hb
    simp only [journey,key,Bool.false_eq_true,if_false,if_neg mid]
  have start := initial_history q z u v last
  unfold statesOf at start suffix
  rw [history,routeEq,path,List.map_append,List.map_append,start,suffix]
  simp only [publication,List.map_cons,List.map_nil,tailAt,publishedHistory,through,
    List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem Staged.published {cp zr}
    (h : Staged q d z tr ts sig) (env : Hardware q)
    (good : (afterBuild z.sign).reg 10 = 0)
    (start : Committing f (publishState (afterBuild z.sign)) a)
    {copy : CopyLoan p .publish (publishState (afterBuild z.sign))}
    (move : CopyRun copy 2096 u cp)
    (next : Clearing f (clearState u) a)
    {zero : ZeroLoan p .clear (clearState u)}
    (gate : Gate q (through (checkedHistory q z) .publish (status.step (afterBuild z.sign))
      (publishState (afterBuild z.sign)) ++ [(.args .clear,u)])
      (signCallees tr ts sig ++ [.copy cp]) (clearState u) .clear zero.m)
    (fill : ZeroRun zero 243296 v zr)
    (final : Settled f (ok.step v) a (resultBytes q.cpu q.cpu) 0) :
    ∃ j, Followed q j (.built ⟨tr,ts,sig,⟨cp,zr⟩⟩) (committedCallees tr ts sig cp zr) := by
  have txn : Transaction g label q.cpu a d z (ok.step v) ⟨tr,ts,sig,⟨cp,zr⟩⟩ :=
    ⟨h.run,.published good start copy move next zero fill,good.symm ▸ final⟩
  have cleared := gate.clear next fill
  have past : Reached q (publishedHistory q z u v) (committedCallees tr ts sig cp zr) (ok.step v) :=
    cleared.step env.toPlatform .ok (fill.resume next.sitePC) rfl
  refine ⟨_,txn.leave (.published good start copy move next zero fill) env past ?_⟩
  have zeroCode : code a = 0 := h.run.sign.signed.built.status.symm.trans good
  exact published_history q z _ _ _ (by rw [selected h.run.front.scalar,if_pos zeroCode])

theorem Staged.pair {w : Boot g label b} {l : StageStates} {k : Fn}
    (h : Staged q d z tr ts sig) (other : Staged w k l tr ts sig)
    (left : Hardware q) (right : Hardware w) (pub : Public a b) :
    ∃ j i ev calls, Followed q j ev calls ∧ Followed w i ev calls := by
  have same : (afterBuild z.sign).reg 10 = (afterBuild l.sign).reg 10 := by
    rw [h.run.sign.signed.built.status,other.run.sign.signed.built.status,pub.status]
  by_cases good : (afterBuild z.sign).reg 10 = 0
  · have good' := same.symm.trans good
    obtain ⟨x,g1,j1⟩ := h.commit left good
    obtain ⟨y,g2,j2⟩ := other.commit right good'
    obtain ⟨u,v,xs,move,moved,clear,second⟩ := x.advance_pair y g1 g2
    obtain ⟨r,c1⟩ := j1.clearing left x move clear
    obtain ⟨o,c2⟩ := j2.clearing right y moved second
    obtain ⟨_,_,_,fill,filled,endL,endR⟩ := clear.advance_pair
      (one := resultBytes q.cpu q.cpu) (two := resultBytes w.cpu w.cpu) second r o
    obtain ⟨j,one⟩ := h.published left good x move clear c1 fill endL
    obtain ⟨i,two⟩ := other.published right good' y moved second c2 filled endR
    exact ⟨j,i,_,_,one,two⟩
  · obtain ⟨j,one⟩ := h.rollback left good
    obtain ⟨i,two⟩ := other.rollback right (fun eq => good (same.trans eq))
    exact ⟨j,i,_,_,one,two⟩

end Discv5.Init.RISCV64

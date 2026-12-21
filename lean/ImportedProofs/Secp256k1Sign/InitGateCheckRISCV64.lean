import ImportedProofs.Secp256k1Sign.InitGateOutputRISCV64
import ImportedProofs.Secp256k1Sign.InitRefusalRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature afterBuild

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

def checkedHistory (q : Boot g label a) (z : StageStates) :=
  signHistory q z ++ [(Block.checkBuild,afterBuild z.sign)]

def publishedHistory (q : Boot g label a) (z : StageStates) (u v : CPU) :=
  through (through (checkedHistory q z) .publish (status.step (afterBuild z.sign))
    (publishState (afterBuild z.sign))) .clear u (clearState u) ++ [(.ok,v)]

variable {z : StageStates} {tr : FrontTrace} {ts : TableTrace} {sig : SignTrace}

theorem Staged.checked (h : Staged q d z tr ts sig) (env : Hardware q) :
    Reached q (checkedHistory q z) (signCallees tr ts sig) (status.step (afterBuild z.sign)) := by
  have result := h.reached.step env.toPlatform .checkBuild
    ⟨h.run.sign.signed.pos,h.run.sign.signed.built.status⟩ rfl
  have norm (u : CPU) : runBlock u a .checkBuild = status.step u := rfl
  rw [norm] at result
  exact result

theorem Staged.commit (h : Staged q d z tr ts sig) (env : Hardware q)
    (good : (afterBuild z.sign).reg 10 = 0) :
    let s := afterBuild z.sign
    Committing f (publishState s) a ∧
    ∃ r : CopyLoan p .publish (publishState s),
      Gate q (checkedHistory q z ++ [(.args .publish,status.step s)]) (signCallees tr ts sig)
        (publishState s) .publish r.m := by
  have run := h.run.sign.signed
  have site := committing run.pos run.built good
  have pos := (build_check run.pos).2.1 good
  have args := (h.checked env).step env.toPlatform (.args .publish) pos rfl
  obtain ⟨_,jump⟩ := args.jump env.toPlatform site.sitePC
  obtain ⟨r,rfl⟩ := env.copy jump (.inr rfl)
  exact ⟨site,r,jump⟩

structure Followed (q : Boot g label a) (j : Journey) (events : ChildTrace) (calls : Callees) :
    Prop where
  recorded : Recorded g label q.cpu a j events
  reached : Reached q (history j a) calls (returned (j .exit))

theorem Transaction.leave {u v last events}
    (h : Transaction g label q.cpu a d z last events)
    (endpoints : Ended p (afterBuild z.sign) a u v last events.tail)
    (env : Hardware q)
    (past : Reached q xs ys last)
    (pathEq : history (journey q.cpu a z u v last) a = xs ++ [(.exit,last)]) :
    Followed q (journey q.cpu a z u v last) (.built events) ys := by
  have close : Closing f last (code a) :=
    Eq.mp (congrArg (Closing f last) h.run.sign.signed.built.status) h.post.ready
  have final := past.step env.toPlatform .exit ⟨close,h.result q.access⟩ rfl
  refine ⟨.built h endpoints,?_⟩
  rw [pathEq]
  exact final

def statesOf (j : Journey) (bs : List Block) : History := bs.map (fun b => (b,j b))

theorem initial_history (q : Boot g label a) (z : StageStates) (u v last : CPU) :
    statesOf (journey q.cpu a z u v last) (opening ++ body) = checkedHistory q z := by
  have first : statesOf (journey q.cpu a z u v last) opening =
      statesOf (openingAt q.cpu z.front.zero z.front.key) opening := by
    apply List.map_congr_left
    intro b hb
    simp only [journey,(beforeKey_iff b).mpr hb,if_true]
  have next : statesOf (journey q.cpu a z u v last) body = statesOf (bodyAt a z) body := by
    apply List.map_congr_left
    intro b hb
    simp only [journey,(body_excludes b hb).1,Bool.false_eq_true,if_false,if_pos hb]
  unfold statesOf at *
  rw [List.map_append,first,next]
  simp only [opening,body,List.map_cons,List.map_nil,openingAt,bodyAt,
    checkedHistory,signHistory,tableHistory,frontHistory,hashHistory,pointHistory,
    copyHistory,keyHistory,initialHistory,through,List.cons_append,List.nil_append]

theorem failed_history (q : Boot g label a) (z : StageStates) (u v last : CPU)
    (routeEq : route a = .failed) :
    history (journey q.cpu a z u v last) a = checkedHistory q z ++ [(.exit,last)] := by
  rw [history,routeEq,path,List.map_append,← initial_history q z u v last]
  rfl

theorem Staged.rollback (h : Staged q d z tr ts sig) (env : Hardware q)
    (bad : (afterBuild z.sign).reg 10 ≠ 0) :
    ∃ j, Followed q j (.built ⟨tr,ts,sig,⟨[],[]⟩⟩) (signCallees tr ts sig) := by
  have run := h.run.sign.signed
  have before := h.run.output q.access.stage.front (q.access.stage.output _ _ _ _ _ _ _ h.run)
  have txn : Transaction g label q.cpu a d z (status.step (afterBuild z.sign)) ⟨tr,ts,sig,⟨[],[]⟩⟩ :=
    ⟨h.run,.rollback bad,rolled_back run.pos run.built bad before⟩
  refine ⟨_,txn.leave (.failed bad) env (h.checked env) ?_⟩
  have nonzero : code a ≠ 0 := fun eq => bad (run.built.status.trans eq)
  exact failed_history q z _ _ _ (by rw [selected h.run.front.scalar,if_neg nonzero])

end Discv5.Init.RISCV64

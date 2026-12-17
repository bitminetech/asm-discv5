import ImportedProofs.Discv5NodesPack.RISCV64Continue

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}
variable {c : Driver p l code R I}

structure ReadGrant (p : Placement) (base : Address) (l : Layout) (code : Address → Prop)
    (initial : Machine) (r : Request) (k : Nat) (rec : Record) (s : Machine) : Prop where
  guard : (∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial))
  load : (∀ t, Kept (tested base (ix r k) r.hi s) t → t.mem = (tested base (ix r k) r.hi s).mem → Ready p t base (link initial))
  read : (∀ t, Kept (tested base (ix r k) r.hi s) t → t.mem = s.mem → WordRead p t (cell l.scratch.base (ix r k)))
  mapping : NodesSend.RISCV64.RecordMapping p (inspectCall base l r k rec (tested base (ix r k) r.hi s))
  text : ∀ q, (Discv5.Requirements.ResultRecord.RISCV64.codeExtent (inspectCall base l r k rec (tested base (ix r k) r.hi s))).Contains q → code q
  resume : ∀ v ys, Discv5.Requirements.ResultRecord.RISCV64.Completed (inspectCall base l r k rec (tested base (ix r k) r.hi s)) v ys → (∀ t, Kept v t → t.mem = v.mem → Ready p t base (link initial))

variable {rec : Record} {ok : Bool}

theorem read_rule (o : Start p base l I R flag code initial) (w : Group p base l code initial flag r i k n 22 s) (choice : Choice r k rec ok)
    (host : ReadGrant p base l code initial r k rec s) :
    Total (Step base c initial) (Audit base c initial) (.read (r.start+k) rec ok) s
      (Inv p base l code initial flag (following r i n k ok)) := by
  have input := w.here.mem.inputs
  obtain ⟨test,atRead⟩ := Group.select w host.guard
  have site : loopTarget (ix r k) r.hi = 23 :=
    if_neg (Nat.not_le_of_lt (fits_next input.data.ready choice.fit))
  rw [site] at atRead
  obtain ⟨call,visit⟩ := Group.inspect o atRead choice.fit choice.atIndex host.load host.read
  have en := visit.args.enter o.space input.valid host.mapping
  let u := (inspectCall base l r k rec (tested base (ix r k) r.hi s))
  have start : BodyReplay base (link initial) s (recordTrace base l (r.start+k)) u := by
    rw [recordTrace,List.append_assoc]
    exact test.append call
  have fit : r.start + k < 16 := by
    have bound := input.data.ready.count
    have := choice.fit
    unfold Request.stop at bound
    omega
  have ends {v ys} (run : Discv5.Requirements.ResultRecord.RISCV64.Completed u v ys) :
      ∃ z, BodyReplay base (link initial) v (continueTrace base ok) z ∧
        Inv p base l code initial flag (following r i n k ok) z ∧ Unchanged l (ramView p s) (ramView p z) := by
    obtain ⟨next,len,stable⟩ := Visit.returned visit en run
    obtain ⟨z,tail,post,same⟩ := Group.continue_step next choice len (host.resume _ _ run)
    exact ⟨z,tail,post,stable.trans same⟩
  constructor
  · obtain ⟨v,ys,run,_⟩ := (links.record.termination (view p u) u en).1
    obtain ⟨z,tail,_⟩ := ends run
    exact ⟨_,_,.inspect start rfl run tail rfl⟩
  · intro e t path
    cases path with
    | inspect front len body suffix width =>
      obtain ⟨eq1,eq2⟩ := front.segment_unique start len
      rw [eq1] at body
      rw [eq2]
      obtain ⟨z,tail,post,same⟩ := ends body
      obtain ⟨rfl,rfl⟩ := suffix.segment_unique tail width
      exact ⟨.inspect fit same visit.args en visit.target visit.back host.text body,post⟩

end Discv5.NodesPack.RISCV64

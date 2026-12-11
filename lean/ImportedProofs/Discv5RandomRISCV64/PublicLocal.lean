import ImportedProofs.Discv5RandomRISCV64.Whole
import ImportedProofs.Discv5ReseedRISCV64.WholePublic

namespace Discv5.Random.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (fetchGranules)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

def accessCount : Op → Nat
  | .load .. | .store .. => 1
  | _ => 0

theorem access_length (op : Op) (s : CPU) : (op.accesses s).length = accessCount op := by
  cases op <;> rfl

def observedFromData (base : Addr) : List Site → List Access → List Access
  | [], _ => []
  | site :: rest, data =>
    match scalarOp site.instr with
    | none => []
    | some op => fetchGranules (base + BitVec.ofNat 64 site.offset) site.encoding.width ++
      data.take (accessCount op) ++ observedFromData base rest (data.drop (accessCount op))

theorem LogicalLocalPath.observations {linked : LinkedImage} {base : Addr} {s out : CPU}
    {sites : List Site} (path : LogicalLocalPath linked base s sites out) :
    wrapperObservations s sites =
      observedFromData base sites (Discv5.Reseed.RISCV64.dataTrace (sites.filterMap projectedInstruction) s) := by
  induction path with
  | nil => rfl
  | @cons s out site rest op atSite tail ih =>
    simp only [wrapperObservations,observedFromData,projectedInstruction,List.filterMap_cons,atSite.projection,
      Option.map_some,Discv5.Reseed.RISCV64.dataTrace]
    rw [atSite.atPC,ih,← access_length op s,List.take_left,List.drop_left]

def noData (site : Site) : Prop := ∃ op, scalarOp site.instr = some op ∧ accessCount op = 0

theorem ScheduledLocal.observations_no_data {layout ordinary linked base before peers sites trace after}
    (path : ScheduledLocal layout ordinary linked base before peers sites trace after)
    (empty : ∀ site ∈ sites, noData site) :
    trace = observedFromData base sites [] := by
  induction path with
  | nil => rfl
  | @cons before next final peer peers site tail remaining s op _ atSite _ _ _ _ _ rest ih =>
    obtain ⟨o,decode,len⟩ := empty site List.mem_cons_self
    have unique := Option.some.inj (atSite.projection.symm.trans decode)
    subst o
    have noAccess : op.accesses s = [] := List.length_eq_zero_iff.mp ((access_length op s).trans len)
    rw [ih (fun site h => empty site (List.mem_cons_of_mem _ h)),noAccess,atSite.atPC]
    simp only [observedFromData,decode,len,List.take_nil,List.drop_nil]

theorem guard_no_data : noData guard := ⟨_,rfl,rfl⟩

theorem clamp_no_data (s : CPU) : ∀ site ∈ clampSites s, noData site := by
  unfold clampSites
  split <;> intro site h <;> simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl | rfl | rfl <;> exact ⟨_,rfl,rfl⟩
  · rcases h with rfl | rfl <;> exact ⟨_,rfl,rfl⟩

theorem args_no_data (linked : LinkedImage) : ∀ site ∈ copyArgumentsBlock linked, noData site := by
  cases linked <;>
    change ∀ site ∈ [Discv5.MsgFinish.RISCV64.moveSite 112 0x854a (.Regidx 10) (.Regidx 18),
      ⟨114, .compressed 0x190c, .C_ADDI4SPN (.Cregidx 3, 44), .ITYPE (176, .Regidx 2, .Regidx 11, .ADDI)⟩], noData site <;>
    intro site h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h <;>
    rcases h with rfl | rfl <;> exact ⟨_,rfl,rfl⟩

theorem resume_no_data : ∀ site ∈ [advanceDestination,loopBranch], noData site := by
  intro site h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> exact ⟨_,rfl,rfl⟩

end Discv5.Random.RISCV64

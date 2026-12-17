import ImportedProofs.Discv5OnNodes.RISCV64ScanTrace
import ImportedProofs.Discv5LookupAdvance.RISCV64Disclose
namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver p base l i peers d code initial}

variable {r : Input} {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l r peers' d' code other}

theorem scan_release_steps (same : ScanPublic c c')
    (o : Start p base l i peers d code initial) (o' : Start p base l r peers' d' code other) {xs ys es fs}
    (left : Chain (Audit c) xs s es t) (right : Chain (Audit c') ys s' fs t')
    (inside : ∀ op ∈ xs, op ∈ route i) (inside' : ∀ op ∈ ys, op ∈ route r)
    (order : xs.map Op.choice = ys.map Op.choice) :
    ScanReleases l i r code peers peers' (ramView p initial) (ramView p other) d d'
      xs ys (ramView p s) (ramView p s') (ramView p t) (ramView p t') := by
  induction left generalizing ys fs s' t' with
  | nil =>
    cases right with
    | nil => exact .nil
    | cons => contradiction
  | @cons a xs _ _ _ _ _ one _ ih =>
    cases right with
    | nil => contradiction
    | @cons b ys _ _ _ _ _ first tail =>
      simp only [List.map_cons,List.cons.injEq] at order
      have later := ih tail (fun op mem => inside op (List.mem_cons_of_mem _ mem))
        (fun op mem => inside' op (List.mem_cons_of_mem _ mem)) order.2
      have align := order.1
      have mem := inside a List.mem_cons_self
      have mem' := inside' b List.mem_cons_self
      cases a <;> cases b <;>
        simp only [Op.choice,Choice.body.injEq,Choice.distances.injEq,Choice.request.injEq] at align <;>
        try contradiction
      case body.body part part' =>
        subst part'
        cases one with
        | body keep =>
          cases first with
          | body keep' => exact .keep (.inl ⟨_,rfl⟩) keep keep' later
      case distances.distances pos pos' =>
        subst pos'
        cases one with
        | distances call _ _ _ _ entry run =>
          cases first with
          | distances call' _ _ _ _ entry' run' =>
            have a := call.setup.trans (distance_frame o call entry run)
            have b := call'.setup.trans (distance_frame o' call' entry' run')
            exact .keep (.inr ⟨_,rfl⟩) ((a.same o.space).queue o.space.valid) ((b.same o'.space).queue o'.space.valid) later
      case request.request pos trial prior pos' trial' prior' =>
        obtain ⟨rfl,kind,count,dist,pick⟩ := align
        cases one with
        | @request _ u _ _ _ _ _ h vacant current en run =>
          cases first with
          | @request _ u' _ _ _ _ _ h' vacant' current' en' run' =>
            have out := scan_request same mem mem' kind count dist pick
              h vacant current h' vacant' current' en en' run run'
            exact .request ((h.setup.same o.space).queue o.space.valid)
              ((h'.setup.same o'.space).queue o'.space.valid) out.2 later
      case done.done =>
        cases one with
        | done call _ _ _ publish =>
          cases first with
          | done call' _ _ _ publish' =>
            exact .done ((call.setup.same o.space).queue o.space.valid)
              ((call'.setup.same o'.space).queue o'.space.valid) publish publish' later

theorem scan_release (same : ScanPublic c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    ScanReleases l i r code peers peers' (ramView p initial) (ramView p other) d d'
      (route i) (route r) (ramView p initial) (ramView p other) (ramView p t) (ramView p t') :=
  scan_release_steps same g.origin g'.origin (g.complete.2 _ _ left).1 (g'.complete.2 _ _ right).1
    (fun _ h => h) (fun _ h => h) same.keys.order

end Discv5.LookupAdvance.RISCV64

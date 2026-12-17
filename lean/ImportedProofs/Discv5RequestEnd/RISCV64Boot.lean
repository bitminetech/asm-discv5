import ImportedProofs.Discv5RequestEnd.RISCV64Head
noncomputable section

namespace Discv5.RequestEnd.RISCV64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def freed (p : Placement) (base : Address) (initial : Machine) (l : Layout) (i : Input) :=
  freeState p base i.request (first p base initial l)

def boot (p : Placement) (base : Address) (initial : Machine) (l : Layout) (i : Input) :=
  purposeState base i.purpose (freed p base initial l i)

def startTrace (base : Address) (initial : Machine) (i : Input) :=
  (((observed initial base (siteAt 0) :: spillTrace initial base 13) ++ setupEvents base) ++ freeTrace base i.request) ++ purposeTrace base i.request

structure AccessAtStart (p : Placement) (base : Address) (initial : Machine) (l : Layout) (i : Input) : Prop where
  grant : ENREndpoint.RISCV64.OrdinaryWrite (put (first p base initial l) .nextPC (fallPC base 17)) (i.request+124) (p.physical (i.request+124)) 1
  ready : Ready p (freed p base initial l i) base (link initial)
  read : ByteRead p (put (freed p base initial l i) .nextPC (fallPC base 18)) (i.request+126)

theorem boot_step {r : Fin 32} (o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 17) s)
    (data : Before l i book d code r (ramView p s))
    (ready : Ready p s base (link initial))
    (grant : ENREndpoint.RISCV64.OrdinaryWrite (put s .nextPC (fallPC base 17)) (i.request+124) (p.physical (i.request+124)) 1)
    (next : Ready p (freeState p base i.request s) base (link initial))
    (readable : ByteRead p (put (freeState p base i.request s) .nextPC (fallPC base 18)) (i.request+126)) :
    let u := purposeState base i.purpose (freeState p base i.request s)
    BodyReplay base (link initial) s (freeTrace base i.request ++ purposeTrace base i.request) u ∧
    Pinned p base l code initial (sitePC base 19) u ∧
    u.regs.get? .x19 = some (i.purpose.zeroExtend 64) ∧
    (∃ r, Released l i book d code r (ramView p u)) ∧
    Writes l (ramView p s) (ramView p u) [cleared i] := by
  dsimp only
  have area := record_inside o.space.valid r.isLt
  have byte : SendMessage.Within (⟨i.request+124,1⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [data.layout.req]
    exact (SendMessage.offset_within (off := 124) (n := 1) area.1
      (by change 124+1 ≤ 152; decide) (by decide)).trans area
  let t := (freeState p base i.request s)
  have path := free_run ready h.pc (h.target.trans (congrArg some o.req)) grant
  have map := o.linear.mapped o.space byte (by decide) (Nat.mod_one _)
  have write : Clear l (reserve l code) i (ramView p s) (ramView p t) :=
    RequestDispatch.RISCV64.store1 s (i.request+124) 0 map
  have same := (RequestDispatch.Store.edit write byte.1).text o.space byte
  have after := data.release write
  have pc : t.regs.get? .PC = some (sitePC base 18) := by
    unfold t freeState stored8
    rw [read_put,fallPC,pc_add base 17 18 _ rfl]
  have carry : Carry s t := (Carry.refl _).store (fallPC base 17) rfl
  have reg := carry.reg
  have target := (reg .x9 (by decide) (by decide) (by decide) (by decide)).trans h.target
  have word : mappedBytes (view p t) (i.request+126#64) 1 = i.purpose := after.request.purpose
  have read := purpose_run next pc (target.trans (congrArg some o.req)) readable word
  refine ⟨path.append read,?_,?_,⟨r,after⟩,
    write_byte o.space write⟩
  · have unchanged (z : Register) (neq : z ≠ .x19) (p1 : z ≠ .PC) (p2 : z ≠ .nextPC) :
        (purposeState base i.purpose t).regs.get? z = t.regs.get? z :=
      advance_other _ _ _ _ _ (by assumption) (by assumption) (by assumption)
    refine ⟨read_put _ _ _,?_,?_,?_,(carry.known h.live).advance _ _ _,?_,?_,?_⟩
    · exact (unchanged .x2 (by decide) (by decide) (by decide)).trans ((reg .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp)
    · exact (unchanged .x26 (by decide) (by decide) (by decide)).trans ((reg .x26 (by decide) (by decide) (by decide) (by decide)).trans h.work)
    · apply Eq.trans _ (carry.fixed.trans h.fixed)
      exact Prod.ext (unchanged .x3 (by decide) (by decide) (by decide))
        (unchanged .x4 (by decide) (by decide) (by decide))
    · exact fun q hit => (same q (.inl (.inl hit))).trans (h.frame q hit)
    · exact (unchanged .x9 (by decide) (by decide) (by decide)).trans target
    · exact (unchanged .x18 (by decide) (by decide) (by decide)).trans ((reg .x18 (by decide) (by decide) (by decide) (by decide)).trans h.status)
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem boot_run (o : Start p base l i book d code initial) (access : AccessAtStart p base initial l i) :
    BodyReplay base (link initial) initial (startTrace base initial i) (boot p base initial l i) ∧
    Pinned p base l code initial (sitePC base 19) (boot p base initial l i) ∧
    (boot p base initial l i).regs.get? .x19 = some (i.purpose.zeroExtend 64) ∧
    (∃ r, Released l i book d code r (ramView p (boot p base initial l i))) ∧
    Writes l (ramView p initial) (ramView p (boot p base initial l i)) [cleared i] := by
  obtain ⟨r,data⟩ := o.origin
  obtain ⟨run,pins,arg,done,written⟩ := boot_step o o.head data o.atFirst access.grant access.ready access.read
  rw [startTrace,List.append_assoc]
  exact ⟨o.initial_path.append run,pins,arg,done,Writes.pre (o.save.same o.space) written⟩

end Discv5.RequestEnd.RISCV64

import ImportedProofs.Discv5OnPong.RISCV64Disclose
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

structure Settlement (c : Driver p base l i d code initial) (es : List Event) (v : Machine) : Prop where
  calls : Chain (ChildSafety c) (route i d) initial es v
  fields : ∀ r, field l i.query r =
    Reference.MsgField.ethlibAddress (OnPong.origin l i.query) (.list i.query.children) r
  scalars : ∀ r : Word, ∀ x, i.query.children[r.toNat]? = some x →
    scalar x = ItemUInt.reference (some (describe x))
  selected : ∀ seq j, accept i = some (seq,j) →
    i.id.length = 8 ∧ number i.query 1 = some seq ∧ matched i = some j
  addresses : ∀ obs, observation i.query = some obs →
    obs.bytes.length = 4 ∨ obs.bytes.length = 16
  queue : after i d = d ∨ (80 ≤ d.capacity - 24 - d.used ∧ after i d = {d with used := d.used+80})
  newer : ∀ seq j k, refresh i seq j = some k →
    k < NodeFind.slotCount ∧ (i.stored k).toNat < seq.toNat
  reject : accept i = none → Unchanged l (ramView p initial) (ramView p v)
  result : Result l i d code (ramView p initial) (ramView p v)

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t := by
  have result := (g.env.complete.2 _ _ run).2.2
  refine ⟨(protection g run).calls,fun _ => rfl,
    fun r x hit => scalar_eq (g.env.origin.before.decoded.child r x hit).1,
    fun _ _ ok => accepted_match ok,fun _ ok => observation_size ok,
    after_queue i d,fun _ _ _ ok => refresh_valid ok,?_,result⟩
  intro miss
  rw [Result,reference,miss] at result
  exact result

end Discv5.OnPong.RISCV64

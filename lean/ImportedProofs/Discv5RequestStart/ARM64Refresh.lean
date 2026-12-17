import ImportedProofs.Discv5RequestStart.ARM64Labels
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

def FillGrant (l : Layout) (i : Input) (a : Args) (j : Fin 32)
    (initial s : State) : Prop :=
  let prev := (boot initial l).mem.read64 (l.state+176)
  let r := (tagged initial.pc l.state (record l j.val).base prev s)
  let u := (typed initial.pc (record l j.val).base a.kind r)
  let v := (refreshed initial.pc (record l j.val).base i.now u)
  (s.mem.canRead (l.scratch.base+8) 8 = true ∧ s.mem.canRead (l.state+176) 8 = true ∧
      s.mem.canWrite (l.state+176) 8 = true ∧ s.mem.canWrite ((record l j.val).base+104) 8 = true) ∧
  Guard initial r ∧ (r.mem.canWrite ((record l j.val).base+124) 1 = true ∧
      r.mem.canWrite ((record l j.val).base+125) 1 = true ∧
      r.mem.canWrite ((record l j.val).base+126) 1 = true ∧
      r.mem.canWrite ((record l j.val).base+127) 1 = true) ∧
  Guard initial u ∧ (u.mem.canRead (l.scratch.base+24) 8 = true ∧ u.mem.canWrite ((record l j.val).base+128) 8 = true) ∧
  Guard initial v ∧ (v.mem.canWrite ((record l j.val).base+136) 1 = true ∧
      v.mem.canWrite ((record l j.val).base+140) 4 = true ∧
      v.mem.canWrite ((record l j.val).base+144) 2 = true)

theorem fill_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.copied j) s) (guard : Guard initial s)
    (host : FillGrant l i a j initial s) :
    Total (Step c) (Audit c) (.body (.fill j)) s (Inv l i a code initial (.ready j)) := by
  obtain ⟨h,hit,prepared⟩ := w
  obtain ⟨idGrant,typeGuard,typeGrant,timeGuard,timeGrant,packGuard,packGrant⟩ := host
  have g := o.space
  have before := (prepared.changed.protected g (inside_table g.valid j.isLt)).core g.valid o.origin.data
  have counter := (prepared.changed.counter g).first (Nat.le_refl 8)
  obtain ⟨one,number,first⟩ :=
    h.number (prev := (boot initial l).mem.read64 (l.state+176)) o guard idGrant before.state counter
  obtain ⟨two,fields,second⟩ := first.kind_store o typeGuard typeGrant
  have taggedCore := ((number.result g).1.protected g).core g.valid before
  have typedCore := ((fields.result g).1.protected g (inside_table g.valid j.isLt)).core g.valid taggedCore
  obtain ⟨three,time,third⟩ := second.deadline o timeGuard timeGrant typedCore.now
  obtain ⟨four,distances,last⟩ := third.distances_store o packGuard packGrant
  have installed := install g prepared number fields time distances
  have old := (prepared.changed.protected g (inside_table g.valid j.isLt)).queue
  have new := (installed.changed.protected g).queue
  exact local_step (((one.append two).append three).append four)
    ⟨old.valid,fun q hit => (new.byte q hit).trans (old.byte q hit).symm⟩
    ⟨last,hit,installed⟩


end Discv5.RequestStart.ARM64

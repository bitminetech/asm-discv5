import ImportedProofs.Discv5RequestStart.X86_64Labels
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

def FillGrant (l : Layout) (i : Input) (a : Args) (j : Fin 32)
    (initial s : Cpu) : Prop :=
  let prev := (byteView (boot initial l).mem).read64 (l.state+176)
  let r := (tagged initial.rip l.state (record l j.val).base prev s)
  let u := (typed initial.rip (record l j.val).base a.kind r)
  let v := (refreshed initial.rip (record l j.val).base i.now u)
  True ∧
  Guard initial r ∧ True ∧
  Guard initial u ∧ True ∧
  Guard initial v ∧ True

theorem fill_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.copied j) s) (guard : Guard initial s)
    (host : FillGrant l i a j initial s) :
    Total (Step c) (Audit auth c) (.body (.fill j)) s (Inv l i a code initial (.ready j)) := by
  obtain ⟨h,hit,prepared⟩ := w
  obtain ⟨idGrant,typeGuard,typeGrant,timeGuard,timeGrant,packGuard,packGrant⟩ := host
  have g := o.space
  have before := (prepared.changed.protected g (inside_table g.valid j.isLt)).core g.valid o.origin.data
  have counter := (prepared.changed.counter g).first (Nat.le_refl 8)
  obtain ⟨one,number,first⟩ :=
    h.number (prev := (byteView (boot initial l).mem).read64 (l.state+176)) o guard idGrant before.state counter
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


end Discv5.RequestStart.X86_64

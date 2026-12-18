import ImportedProofs.Discv5Timers.Paired
import ImportedProofs.Discv5Timers.RISCV64Comparable

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

variable {b' : Calls} {other s' t' u' : Machine} {c' : Driver p base l i b' allocated code other}

inductive Disclosure (c : Driver p base l i b allocated code initial) (c' : Driver p base l i b' allocated code other) :
    Op → Machine → Machine → Machine → Machine → Prop where
  | body {op s s' t t'} (inside : internal op) : Disclosure c c' op s s' t t'
  | retire (r : Fin 32) {s s' u u' t t'}
      (first : u = request_endCall s base l.scratch.base (request l r.val)) (second : u' = request_endCall s' base l.scratch.base (request l r.val))
      (same : (b.endingAt l (ramView p u) r) = (b'.endingAt l (ramView p u') r))
      (allowed : RequestEnd.Releases l (b.endingAt l (ramView p u) r) (borrow l code) (b.answer r).book (b'.answer r).book (ramView p u) (ramView p u') (b.retire r) (b'.retire r) (ramView p t) (ramView p t')) :
      Disclosure c c' (.retire r.val) s s' t t'
  | ping (j : Nat) {s s' u u' t t'}
      (first : u = request_startCall s base l.scratch.base (node l j)) (second : u' = request_startCall s' base l.scratch.base (node l j))
      (allowed : RequestStart.Releases (pingLayout l) (borrow l code) (RequestStart.deliveries (pingLayout l) (ramView p u) (pingArgs l j) b.ping)
        (RequestStart.deliveries (pingLayout l) (ramView p u') (pingArgs l j) b'.ping) (ramView p u) (ramView p u') (ramView p t) (ramView p t')) :
      Disclosure c c' (.ping j) s s' t t'
  | start {s s' u u' t t'}
      (first : u = lookup_startCall s base l.scratch.base (l.state)) (second : u' = lookup_startCall s' base l.scratch.base (l.state))
      (same : (b.seedAt l (ramView p u)) = (b'.seedAt l (ramView p u')))
      (allowed : LookupStart.Releases l (b.seedAt l (ramView p u)) (borrow l code) b.seed.directory b'.seed.directory (ramView p u) (ramView p u') b.refresh b'.refresh (ramView p t) (ramView p t')) :
      Disclosure c c' .start s s' t t'
  | advance (k : Fin 4) {s s' u u' t t'}
      (first : u = lookup_advanceCall s base l.scratch.base (lookup l k.val)) (second : u' = lookup_advanceCall s' base l.scratch.base (lookup l k.val))
      (same : (b.advanceAt l (ramView p u) k) = (b'.advanceAt l (ramView p u') k))
      (allowed : LookupAdvance.Releases (advanceLayout l) (b.advanceAt l (ramView p u) k) (borrow l code) (b.row k).book (b'.row k).book (ramView p u) (ramView p u') (b.next k) (b'.next k) (LookupAdvance.route (b.advanceAt l (ramView p u) k)) (ramView p u) (ramView p u') (ramView p t) (ramView p t')) :
      Disclosure c c' (.advance k.val) s s' t t'

theorem match_audit (same : Comparable c c') {e f : Event}
    (prior : Reached c op s) (prior' : Reached c' op s')
    (left : Audit c op s e t) (right : Audit c' op s' f t') :
    e = f ∧ Disclosure c c' op s s' t t' := by
  generalize he : op = op' at right
  cases left with
  | body inside _ =>
    subst op'
    cases right with
    | body _ _ => exact ⟨congrArg Event.body (local_trace same _),.body inside⟩
    | _ => exact False.elim inside
  | @retire r _ u _ ys _ _ call _ en run =>
    cases right with
    | body inside _ => cases he; exact False.elim inside
    | @retire r' _ u' _ ys' _ _ call' _ en' run' =>
      have fixed : r = r' := Fin.ext (Op.retire.inj he)
      subst r'
      have shared := same.retire r s s' u u' prior prior' call call'
      obtain ⟨path,input,allowed⟩ := shared.apply en en' run run'
      exact ⟨congrArg₂ Event.retire (local_trace same (.retire r.val)) path,
        .retire r call call' input allowed⟩
    | _ => cases he
  | @ping j _ u _ ys _ _ call _ en run =>
    cases right with
    | body inside _ => cases he; exact False.elim inside
    | @ping j' _ u' _ ys' _ _ call' _ en' run' =>
      have fixed : j = j' := (Op.ping.inj he)
      subst j'
      have shared := same.ping j s s' u u' prior prior' call call'
      have path := RISCV64.discv5_request_start.equal.publicTrace _ _ _ _ _ _ _ _ _ (c.ping j u) (c'.ping j u') en en' shared _ _ _ _ run run'
      have allowed := RISCV64.discv5_request_start.equal.disclosure _ _ _ _ _ _ _ _ _ (c.ping j u) (c'.ping j u') en en' shared _ _ _ _ run run'
      exact ⟨congrArg₂ Event.ping (local_trace same (.ping j)) path,
        .ping j call call' allowed⟩
    | _ => cases he
  | @start _ u _ ys _ _ call _ en run =>
    cases right with
    | body inside _ => cases he; exact False.elim inside
    | @start _ u' _ ys' _ _ call' _ en' run' =>
      have shared := same.refresh s s' u u' prior prior' call call'
      obtain ⟨path,input,allowed⟩ := shared.apply en en' run run'
      exact ⟨congrArg₂ Event.start (local_trace same .start) path,
        .start call call' input allowed⟩
    | _ => cases he
  | @advance k _ u _ ys _ _ call _ en run =>
    cases right with
    | body inside _ => cases he; exact False.elim inside
    | @advance k' _ u' _ ys' _ _ call' _ en' run' =>
      have fixed : k = k' := Fin.ext (Op.advance.inj he)
      subst k'
      have shared := same.advance k s s' u u' prior prior' call call'
      obtain ⟨path,input,allowed⟩ := shared.apply en en' run run'
      exact ⟨congrArg₂ Event.advance (local_trace same (.advance k.val)) path,
        .advance k call call' input allowed⟩
    | _ => cases he

def Paired (c : Driver p base l i b allocated code initial) (c' : Driver p base l i b' allocated code other)
    (op : Op) (before : Machine × Machine) (e : Event) (after : Machine × Machine) :=
  Checked l code b i (ramView p) (Audit c) op before.1 e after.1 ∧
  Checked l code b' i (ramView p) (Audit c') op before.2 e after.2 ∧
  Disclosure c c' op before.1 before.2 after.1 after.2

def Releases (c : Driver p base l i b allocated code initial) (c' : Driver p base l i b' allocated code other)
    (es : List Event) (v w : Machine) :=
  Chain (Paired c c') (route i allocated) (initial,other) es (v,w)

theorem disclose (g : Boundary c) (g' : Boundary c') (same : Comparable c c')
    {es fs} (run : Execution c es t) (run' : Execution c' fs t') :
    es = fs ∧ Releases c c' es t t' := by
  have one := (g.env.rules.observed.complete g.env.origin.schedule rfl).2 _ _ run
  have two := (g'.env.rules.observed.complete g'.env.origin.schedule rfl).2 _ _ run'
  refine pair_chains (pair := Paired c c') ?_ one.1 two.1
  intro op s s' e f t t' left right
  obtain ⟨rfl,allow⟩ := match_audit same left.1 right.1 left.2.1 right.2.1
  exact ⟨rfl,left.2,right.2,allow⟩

end Discv5.Timers.RISCV64

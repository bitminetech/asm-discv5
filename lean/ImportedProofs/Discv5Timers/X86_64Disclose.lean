import ImportedProofs.Discv5Timers.Paired
import ImportedProofs.Discv5Timers.X86_64Comparable

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



variable {b' : Calls} {other s' t' u' : Cpu} {c' : Driver l i b' allocated code other}

inductive Disclosure (c : Driver l i b allocated code initial) (c' : Driver l i b' allocated code other) :
    Op → Cpu → Cpu → Cpu → Cpu → Prop where
  | body {op s s' t t'} (inside : internal op) : Disclosure c c' op s s' t t'
  | retire (r : Fin 32) {s s' u u' t t'}
      (first : u = request_endCall initial.rip s) (second : u' = request_endCall other.rip s')
      (same : (b.endingAt l (byteView u.mem) r) = (b'.endingAt l (byteView u'.mem) r))
      (allowed : RequestEnd.Releases l (b.endingAt l (byteView u.mem) r) (borrow l code) (b.answer r).book (b'.answer r).book (byteView u.mem) (byteView u'.mem) (b.retire r) (b'.retire r) (byteView t.mem) (byteView t'.mem)) :
      Disclosure c c' (.retire r.val) s s' t t'
  | ping (j : Nat) {s s' u u' t t'}
      (first : u = request_startCall initial.rip s) (second : u' = request_startCall other.rip s')
      (allowed : RequestStart.Releases (pingLayout l) (borrow l code) (RequestStart.deliveries (pingLayout l) (byteView u.mem) (pingArgs l j) b.ping)
        (RequestStart.deliveries (pingLayout l) (byteView u'.mem) (pingArgs l j) b'.ping) (byteView u.mem) (byteView u'.mem) (byteView t.mem) (byteView t'.mem)) :
      Disclosure c c' (.ping j) s s' t t'
  | start {s s' u u' t t'}
      (first : u = lookup_startCall initial.rip s) (second : u' = lookup_startCall other.rip s')
      (same : (b.seedAt l (byteView u.mem)) = (b'.seedAt l (byteView u'.mem)))
      (allowed : LookupStart.Releases l (b.seedAt l (byteView u.mem)) (borrow l code) b.seed.directory b'.seed.directory (byteView u.mem) (byteView u'.mem) b.refresh b'.refresh (byteView t.mem) (byteView t'.mem)) :
      Disclosure c c' .start s s' t t'
  | advance (k : Fin 4) {s s' u u' t t'}
      (first : u = lookup_advanceCall initial.rip s) (second : u' = lookup_advanceCall other.rip s')
      (same : (b.advanceAt l (byteView u.mem) k) = (b'.advanceAt l (byteView u'.mem) k))
      (allowed : LookupAdvance.Releases (advanceLayout l) (b.advanceAt l (byteView u.mem) k) (borrow l code) (b.row k).book (b'.row k).book (byteView u.mem) (byteView u'.mem) (b.next k) (b'.next k) (LookupAdvance.route (b.advanceAt l (byteView u.mem) k)) (byteView u.mem) (byteView u'.mem) (byteView t.mem) (byteView t'.mem)) :
      Disclosure c c' (.advance k.val) s s' t t'

theorem match_audit (same : Comparable c c') {e f : Event}
    (prior : Reached c op s) (prior' : Reached c' op s')
    (left : Audit auth c op s e t) (right : Audit auth c' op s' f t') :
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
      have path := X86_64.discv5_request_start.equal.publicTrace _ _ _ _ _ _ _ auth auth (c.ping j u) (c'.ping j u') en en' shared _ _ _ _ run run'
      have allowed := X86_64.discv5_request_start.equal.disclosure _ _ _ _ _ _ _ auth auth (c.ping j u) (c'.ping j u') en en' shared _ _ _ _ run run'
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

def Paired (auth : MsgFinish.X86_64.Authority) (c : Driver l i b allocated code initial) (c' : Driver l i b' allocated code other)
    (op : Op) (before : Cpu × Cpu) (e : Event) (after : Cpu × Cpu) :=
  Checked l code b i ((fun v : Cpu => byteView v.mem)) (Audit auth c) op before.1 e after.1 ∧
  Checked l code b' i ((fun v : Cpu => byteView v.mem)) (Audit auth c') op before.2 e after.2 ∧
  Disclosure c c' op before.1 before.2 after.1 after.2

def Releases (auth : MsgFinish.X86_64.Authority) (c : Driver l i b allocated code initial) (c' : Driver l i b' allocated code other)
    (es : List Event) (v w : Cpu) :=
  Chain (Paired auth c c') (route i allocated) (initial,other) es (v,w)

theorem disclose (g : Boundary auth c) (g' : Boundary auth c') (same : Comparable c c')
    {es fs} (run : Execution c es t) (run' : Execution c' fs t') :
    es = fs ∧ Releases auth c c' es t t' := by
  have one := (g.env.rules.observed.complete g.env.origin.schedule rfl).2 _ _ run
  have two := (g'.env.rules.observed.complete g'.env.origin.schedule rfl).2 _ _ run'
  refine pair_chains (pair := Paired auth c c') ?_ one.1 two.1
  intro op s s' e f t t' left right
  obtain ⟨rfl,allow⟩ := match_audit same left.1 right.1 left.2.1 right.2.1
  exact ⟨rfl,left.2,right.2,allow⟩

end Discv5.Timers.X86_64

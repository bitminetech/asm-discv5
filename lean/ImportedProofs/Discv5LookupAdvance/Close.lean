import ImportedProofs.Discv5LookupAdvance.Answer

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Crypto.Baseline (Region)
open SendMessage (Within offsets_apart offset_within)
open SendMessage.Layout (atOffset)

def activeField (l : Layout) (k : Fin 4) := atOffset (lookupArea l k) 32 8

def Closed (l : Layout) (code : Word → Prop) (k : Fin 4) (m n : Memory) :=
  Store l (loan l code) m n ((lookupArea l k).base+32) 8 0

structure ReadyDone (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Word → Prop) (m : Memory) : Prop where
  space : Space l d (loan l code)
  core : Core m l d
  target : Identified m (lookupArea l i.lookup).base i.target
  found : m.read64 ((lookupArea l i.lookup).base+40) = i.found
  inactive : m.read64 ((lookupArea l i.lookup).base+32) = 0
  cap : d.capacity = i.capacity
  used : d.used = i.used

variable {l : Layout} {i : Input} {peers : Peers} {code : Word → Prop}
  {initial m n t : Memory} {d : SendMessage.Input} {p : Progress} {k : Fin 4}

theorem active_inside (v : l.Valid d) (k : Fin 4) : Within (activeField l k) (lookupArea l k) :=
  offset_within (lookup_inside v k).1 (by change 32+8 ≤ 1848; decide) (by decide)

theorem Closed.change (h : Closed l code k m n) (g : Space l d (loan l code)) :
    Edit l (loan l code) (activeField l k) m n := Store.edit h (active_inside g.valid k).1

theorem Closed.next (h : Closed l code i.lookup m n) (s : StateAt l d (loan l code) i.free m)
    (data : Header l i m) (cap : d.capacity = i.capacity) (used : d.used = i.used) :
    ReadyDone l i d code n := by
  have g := s.space
  have sub := lookup_inside g.valid i.lookup
  have sz : (lookupArea l i.lookup).bytes = 1848 := rfl
  have edit := h.change g
  have patch : LookupEdit l (loan l code) i.lookup m n :=
    ⟨edit.enlarge (active_inside g.valid i.lookup)⟩
  have left := offset_within (off := 0) (n := 32) sub.1 (by omega) (by decide)
  have right := offset_within (off := 40) (n := 8) sub.1 (by omega) (by decide)
  have same := edit.field g (left.trans sub)
    (offsets_apart sub.1 (by decide) (by omega) (by decide) (by decide))
  have saved := edit.field g (right.trans sub) (SendMessage.disjoint_flip
    (offsets_apart sub.1 (by decide) (by omega) (by decide) (by decide)))
  refine ⟨g,patch.core g s.data,?_,(saved.first (Nat.le_refl 8)).trans data.found,Store.word h,cap,used⟩
  intro r hr
  have eq := same.octet r hr
  simp only [atOffset,BitVec.add_zero] at eq
  exact eq.trans (data.target r hr)

theorem ReadyDone.keep (h : ReadyDone l i d code m) (frame : Temporary l code m n) :
    ReadyDone l i d code n := by
  have g := h.space
  have unchanged := frame.same g
  have stable := (unchanged.state g.valid).inside (lookup_inside g.valid i.lookup)
  have prefixArea : Within (SendMessage.workPrefix l) l.scratch :=
    g.scratch_inside (by decide) (by decide)
  have protectedData : Protected l m n :=
    ⟨⟨prefixArea.1,fun q b => unchanged q (.inr (.inl (prefixArea.2 q b)))⟩,
      ⟨g.valid.actions.1,fun q b => unchanged q (.inr (.inr b))⟩,fun q b _ _ => unchanged q (.inl b)⟩
  exact ⟨g,protectedData.core g.valid h.core,fun r hr =>
    (stable.octet r (by change r < 1848; omega)).trans (h.target r hr),
    (stable.word 40 (by change 40+8 ≤ 1848; decide)).trans h.found,
    (stable.word 32 (by change 32+8 ≤ 1848; decide)).trans h.inactive,h.cap,h.used⟩

end Discv5.LookupAdvance

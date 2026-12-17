import ImportedProofs.Discv5RequestStart.ARM64Number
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

theorem exec1 (m : Memory) (a v q : Address) :
    (m.write8 a (v.truncate 8)).canExec q 4 = m.canExec q 4 := by
  let bs := [v.extractLsb' 0 8]
  have eq : m.write8 a (v.truncate 8) = m.writeBytes a bs := by
    simp only [bs,Memory.writeBytes]
    rfl
  rw [eq,Memory.canExec,Memory.canExec,Copy.ARM64.writeBytes_allPerm]

theorem exec2 (m : Memory) (a v q : Address) :
    (m.write16 a (v.truncate 16)).canExec q 4 = m.canExec q 4 := by
  let bs := [(v.truncate 16).extractLsb' 0 8, (v.truncate 16).extractLsb' 8 8]
  have eq : m.write16 a (v.truncate 16) = m.writeBytes a bs := by
    simp only [Memory.write16,bs,Memory.writeBytes,BitVec.add_zero]
  rw [eq,Memory.canExec,Memory.canExec,Copy.ARM64.writeBytes_allPerm]

theorem exec4 (m : Memory) (a v q : Address) :
    (m.write32 a (v.truncate 32)).canExec q 4 = m.canExec q 4 := by
  let bs := [(v.truncate 32).extractLsb' 0 8, (v.truncate 32).extractLsb' 8 8, (v.truncate 32).extractLsb' 16 8, (v.truncate 32).extractLsb' 24 8]
  have eq : m.write32 a (v.truncate 32) = m.writeBytes a bs := by
    simp only [Memory.write32,bs,Memory.writeBytes,BitVec.add_zero]
    repeat rw [BitVec.add_assoc]
    rfl
  rw [eq,Memory.canExec,Memory.canExec,Copy.ARM64.writeBytes_allPerm]

theorem Pinned.loaded_after {pc : Address} {n : Memory}
    (h : Pinned l a code initial j.val pc s) (o : Start l i a code initial)
    (guard : Guard initial s) (change : Edit l code (record l j.val) s.mem n)
    (exec : ∀ q, n.canExec q 4 = s.mem.canExec q 4) : ImageLoaded initial.pc n := by
  have saved := h.frame.trans (change.text o.space (record_inside o.space.valid j.isLt))
  exact o.loaded (s := {s with mem := n})
    (fun q hit => (saved.text q hit).trans (save_text o.space o.save q hit))
    (fun q => (exec _).trans (guard q))

theorem Pinned.typed_loaded {pc : Address} (h : Pinned l a code initial j.val pc s)
    (o : Start l i a code initial) (guard : Guard initial s) :
    typedLoaded initial.pc (record l j.val).base a.kind s := by
  let m1 := s.mem.write8 ((record l j.val).base+124) ((1#64).truncate 8)
  have x1 (q : Address) : m1.canExec q 4 = s.mem.canExec q 4 :=
    (exec1 s.mem ((record l j.val).base+124) (1#64) q)
  have p1 : Patch l code s.mem m1 j 124 1 (1#64) :=
    RequestDispatch.ARM64.store1 s.mem ((record l j.val).base+124) (1#64)
  have e1 := p1.change o.space (by decide) (by decide)
  let m2 := m1.write8 ((record l j.val).base+125) (a.kind.truncate 8)
  have x2 (q : Address) : m2.canExec q 4 = s.mem.canExec q 4 :=
    (exec1 m1 ((record l j.val).base+125) a.kind q).trans (x1 q)
  have p2 : Patch l code m1 m2 j 125 1 a.kind :=
    RequestDispatch.ARM64.store1 m1 ((record l j.val).base+125) a.kind
  have e2 := e1.trans (p2.change o.space (by decide) (by decide))
  let m3 := m2.write8 ((record l j.val).base+126) ((a.kind >>> 8).truncate 8)
  have x3 (q : Address) : m3.canExec q 4 = s.mem.canExec q 4 :=
    (exec1 m2 ((record l j.val).base+126) (a.kind >>> 8) q).trans (x2 q)
  have p3 : Patch l code m2 m3 j 126 1 (a.kind >>> 8) :=
    RequestDispatch.ARM64.store1 m2 ((record l j.val).base+126) (a.kind >>> 8)
  have e3 := e2.trans (p3.change o.space (by decide) (by decide))
  let m4 := m3.write8 ((record l j.val).base+127) ((a.kind >>> 16).truncate 8)
  have x4 (q : Address) : m4.canExec q 4 = s.mem.canExec q 4 :=
    (exec1 m3 ((record l j.val).base+127) (a.kind >>> 16) q).trans (x3 q)
  have p4 : Patch l code m3 m4 j 127 1 (a.kind >>> 16) :=
    RequestDispatch.ARM64.store1 m3 ((record l j.val).base+127) (a.kind >>> 16)
  have e4 := e3.trans (p4.change o.space (by decide) (by decide))
  exact ⟨h.loaded_after o guard e1 x1,
    h.loaded_after o guard e2 x2,
    h.loaded_after o guard e3 x3,
    h.loaded_after o guard e4 x4⟩

theorem Pinned.packed_loaded {pc : Address} (h : Pinned l a code initial j.val pc s)
    (o : Start l i a code initial) (guard : Guard initial s) :
    packedLoaded initial.pc (record l j.val).base a.count a.distances s := by
  let m1 := s.mem.write8 ((record l j.val).base+136) (a.count.truncate 8)
  have x1 (q : Address) : m1.canExec q 4 = s.mem.canExec q 4 :=
    (exec1 s.mem ((record l j.val).base+136) a.count q)
  have p1 : Patch l code s.mem m1 j 136 1 a.count :=
    RequestDispatch.ARM64.store1 s.mem ((record l j.val).base+136) a.count
  have e1 := p1.change o.space (by decide) (by decide)
  let m2 := m1.write32 ((record l j.val).base+140) (a.distances.truncate 32)
  have x2 (q : Address) : m2.canExec q 4 = s.mem.canExec q 4 :=
    (exec4 m1 ((record l j.val).base+140) a.distances q).trans (x1 q)
  have p2 : Patch l code m1 m2 j 140 4 a.distances :=
    RequestDispatch.ARM64.store4 m1 ((record l j.val).base+140) a.distances
  have e2 := e1.trans (p2.change o.space (by decide) (by decide))
  let m3 := m2.write16 ((record l j.val).base+144) ((a.distances >>> 32).truncate 16)
  have x3 (q : Address) : m3.canExec q 4 = s.mem.canExec q 4 :=
    (exec2 m2 ((record l j.val).base+144) (a.distances >>> 32) q).trans (x2 q)
  have p3 : Patch l code m2 m3 j 144 2 (a.distances >>> 32) :=
    RequestDispatch.ARM64.store2 m2 ((record l j.val).base+144) (a.distances >>> 32)
  have e3 := e2.trans (p3.change o.space (by decide) (by decide))
  exact ⟨h.loaded_after o guard e1 x1,
    h.loaded_after o guard e2 x2,
    h.loaded_after o guard e3 x3⟩


end Discv5.RequestStart.ARM64

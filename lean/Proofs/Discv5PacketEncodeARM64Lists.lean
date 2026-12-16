import Proofs.Discv5PacketEncodeARM64Word

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 7400000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

open Discv5.Baseline

theorem putWord_perm (s : State) (addr value a : Addr) :
    (putWord s addr value).mem.perm a = s.mem.perm a := by
  change (s.mem.write64 addr value).perm a = _
  rw [Discv5.Bucket.ARM64.write64_bytes,Discv5.Copy.ARM64.writeBytes_perm]

theorem putWord_memory (s : State) (addr value : Addr) {m : Memory} (prior : s.mem = m) :
    (putWord s addr value).mem = m.write64 addr value := by
  exact congrArg (fun mem => mem.write64 addr value) prior

def aadList1 (s : State) :=
  putWord (s) (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25))
def aadList2 (s : State) :=
  ((aadList1 s).writeReg64 (.gpr 9) (536#64)).advancePC
def aadList3 (s : State) :=
  putWord (aadList2 s) (s.readReg64 (.gpr 19) + 528#64) (536#64)
def aadList4 (s : State) :=
  ((aadList3 s).writeReg64 (.gpr 9) (24#64)).advancePC
def aadListState (s : State) :=
  putWord (aadList4 s) (s.readReg64 (.gpr 19) + 536#64) (24#64)

def aadListTrace (s : State) : List (State × Instr) :=
  [(s,.str .X64 (.gpr 25) (.Offset (.gpr 19) 544)),
   (aadList1 s,.moveWide .W64 .MOVZ (.gpr 9) 536 0),
   (aadList2 s,.str .X64 (.gpr 9) (.Offset (.gpr 19) 528)),
   (aadList3 s,.moveWide .W64 .MOVZ (.gpr 9) 24 0),
   (aadList4 s,.str .X64 (.gpr 9) (.Offset (.gpr 19) 536))]

theorem aadList_path (rel : Relocations base p calls) (start : Cursor base calls 92 s)
    (fit : Region.Valid ⟨base,624⟩) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.readReg64 (.gpr 19) + 544#64) 8 = true)
    (sep0 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.readReg64 (.gpr 19) + 544#64) + BitVec.ofNat 64 k))
    (w2 : s.mem.canWrite (s.readReg64 (.gpr 19) + 528#64) 8 = true)
    (sep2 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.readReg64 (.gpr 19) + 528#64) + BitVec.ofNat 64 k))
    (w4 : s.mem.canWrite (s.readReg64 (.gpr 19) + 536#64) 8 = true)
    (sep4 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.readReg64 (.gpr 19) + 536#64) + BitVec.ofNat 64 k)) :
    let t := aadListState s
    Path base calls s (aadListTrace s) t ∧ Cursor base calls 97 t ∧
    t.readReg64 (.gpr 9) = 24#64 ∧
    t.sp = s.sp ∧ t.mem = (((s.mem.write64 (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25))).write64 (s.readReg64 (.gpr 19) + 528#64) (536#64)).write64 (s.readReg64 (.gpr 19) + 536#64) (24#64)) ∧
    ∀ a, t.mem.perm a = s.mem.perm a := by
  let u1 := aadList1 s
  have both0 : Path base calls s [(s,.str .X64 (.gpr 25) (.Offset (.gpr 19) 544))] u1 ∧
      Cursor base calls 93 u1 :=
    store_dword (j := 93) rel start fit (.gpr 25) (.gpr 19) 544
      (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25)) rfl rfl aligned rfl rfl w0 sep0
  have e0 := both0.1
  have c1 := both0.2
  have mem0 : u1.mem = (s.mem.write64 (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25))) :=
    putWord_memory s (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25)) rfl
  have perms0 (a : Addr) : u1.mem.perm a = s.mem.perm a :=
    (putWord_perm s (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25)) a).trans (rfl)
  let u2 := aadList2 s
  have c2 : Cursor base calls 94 u2 := by
    refine ⟨c1.live,?_,c1.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]; rfl
  have a1 : (program base calls).evalInst (.moveWide .W64 .MOVZ (.gpr 9) 536 0) u1 = u2 :=
    rfl
  have e1 : Path base calls u1 [(u1,.moveWide .W64 .MOVZ (.gpr 9) 536 0)] u2 :=
    c1.more rel rfl a1 (.done _)
  let u3 := aadList3 s
  have both2 : Path base calls u2 [(u2,.str .X64 (.gpr 9) (.Offset (.gpr 19) 528))] u3 ∧
      Cursor base calls 95 u3 :=
    store_dword (j := 95) rel c2 fit (.gpr 9) (.gpr 19) 528
      (s.readReg64 (.gpr 19) + 528#64) (536#64) rfl rfl aligned rfl rfl (by
      unfold Memory.canWrite
      rw [same_grant (n := u2.mem) (m := s.mem) (perms0)]
      exact w2) sep2
  have e2 := both2.1
  have c3 := both2.2
  have mem2 : u3.mem = ((s.mem.write64 (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25))).write64 (s.readReg64 (.gpr 19) + 528#64) (536#64)) :=
    putWord_memory u2 (s.readReg64 (.gpr 19) + 528#64) (536#64) mem0
  have perms2 (a : Addr) : u3.mem.perm a = s.mem.perm a :=
    (putWord_perm u2 (s.readReg64 (.gpr 19) + 528#64) (536#64) a).trans (perms0 a)
  let u4 := aadList4 s
  have c4 : Cursor base calls 96 u4 := by
    refine ⟨c3.live,?_,c3.image⟩
    change u3.pc + 4#64 = _
    rw [c3.pc,sitePC,BitVec.add_assoc]; rfl
  have a3 : (program base calls).evalInst (.moveWide .W64 .MOVZ (.gpr 9) 24 0) u3 = u4 :=
    rfl
  have e3 : Path base calls u3 [(u3,.moveWide .W64 .MOVZ (.gpr 9) 24 0)] u4 :=
    c3.more rel rfl a3 (.done _)
  let u5 := aadListState s
  have both4 : Path base calls u4 [(u4,.str .X64 (.gpr 9) (.Offset (.gpr 19) 536))] u5 ∧
      Cursor base calls 97 u5 :=
    store_dword (j := 97) rel c4 fit (.gpr 9) (.gpr 19) 536
      (s.readReg64 (.gpr 19) + 536#64) (24#64) rfl rfl aligned rfl rfl (by
      unfold Memory.canWrite
      rw [same_grant (n := u4.mem) (m := s.mem) (perms2)]
      exact w4) sep4
  have e4 := both4.1
  have c5 := both4.2
  have mem4 : u5.mem = (((s.mem.write64 (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25))).write64 (s.readReg64 (.gpr 19) + 528#64) (536#64)).write64 (s.readReg64 (.gpr 19) + 536#64) (24#64)) :=
    putWord_memory u4 (s.readReg64 (.gpr 19) + 536#64) (24#64) mem2
  have perms4 (a : Addr) : u5.mem.perm a = s.mem.perm a :=
    (putWord_perm u4 (s.readReg64 (.gpr 19) + 536#64) (24#64) a).trans (perms2 a)
  exact ⟨e0.append (e1.append (e2.append (e3.append (e4)))),c5,rfl,rfl,mem4,perms4⟩

def plainList1 (s : State) :=
  ((s).writeReg64 (.gpr 9) (s.readReg64 (.gpr 25) - 16#64)).advancePC
def plainList2 (s : State) :=
  putWord (plainList1 s) (s.sp + 16#64) (s.readReg64 (.gpr 25) - 16#64)
def plainList3 (s : State) :=
  ((plainList2 s).writeReg64 (.gpr 17) (520#64)).advancePC
def plainList4 (s : State) :=
  putWord (plainList3 s) (s.sp + 0#64) (520#64)
def plainList5 (s : State) :=
  ((plainList4 s).writeReg64 (.gpr 17) (24#64)).advancePC
def plainListState (s : State) :=
  putWord (plainList5 s) (s.sp + 8#64) (24#64)

def plainListTrace (s : State) : List (State × Instr) :=
  [(s,.addSubImm .W64 .SUB (.gpr 9) (.gpr 25) 16 false),
   (plainList1 s,.str .X64 (.gpr 9) (.Offset .sp 16)),
   (plainList2 s,.moveWide .W64 .MOVZ (.gpr 17) 520 0),
   (plainList3 s,.str .X64 (.gpr 17) (.Offset .sp 0)),
   (plainList4 s,.moveWide .W64 .MOVZ (.gpr 17) 24 0),
   (plainList5 s,.str .X64 (.gpr 17) (.Offset .sp 8))]

theorem plainList_path (rel : Relocations base p calls) (start : Cursor base calls 97 s)
    (fit : Region.Valid ⟨base,624⟩) (aligned : s.spAligned = true)
    (w1 : s.mem.canWrite (s.sp + 16#64) 8 = true)
    (sep1 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.sp + 16#64) + BitVec.ofNat 64 k))
    (w3 : s.mem.canWrite (s.sp + 0#64) 8 = true)
    (sep3 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.sp + 0#64) + BitVec.ofNat 64 k))
    (w5 : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (sep5 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.sp + 8#64) + BitVec.ofNat 64 k)) :
    let t := plainListState s
    Path base calls s (plainListTrace s) t ∧ Cursor base calls 103 t ∧
    t.readReg64 (.gpr 9) = s.readReg64 (.gpr 25) - 16#64 ∧
    t.readReg64 (.gpr 17) = 24#64 ∧
    t.sp = s.sp ∧ t.mem = (((s.mem.write64 (s.sp + 16#64) (s.readReg64 (.gpr 25) - 16#64)).write64 (s.sp + 0#64) (520#64)).write64 (s.sp + 8#64) (24#64)) ∧
    ∀ a, t.mem.perm a = s.mem.perm a := by
  let u1 := plainList1 s
  have c1 : Cursor base calls 98 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have a0 : (program base calls).evalInst (.addSubImm .W64 .SUB (.gpr 9) (.gpr 25) 16 false) s = u1 :=
    Discv5.Action.ARM64.sub_imm base s (.gpr 9) (.gpr 25) 16
  have e0 : Path base calls s [(s,.addSubImm .W64 .SUB (.gpr 9) (.gpr 25) 16 false)] u1 :=
    start.more rel rfl a0 (.done _)
  let u2 := plainList2 s
  have both1 : Path base calls u1 [(u1,.str .X64 (.gpr 9) (.Offset .sp 16))] u2 ∧
      Cursor base calls 99 u2 :=
    store_dword (j := 99) rel c1 fit (.gpr 9) .sp 16
      (s.sp + 16#64) (s.readReg64 (.gpr 25) - 16#64) rfl rfl aligned rfl rfl w1 sep1
  have e1 := both1.1
  have c2 := both1.2
  have mem1 : u2.mem = (s.mem.write64 (s.sp + 16#64) (s.readReg64 (.gpr 25) - 16#64)) :=
    putWord_memory u1 (s.sp + 16#64) (s.readReg64 (.gpr 25) - 16#64) rfl
  have perms1 (a : Addr) : u2.mem.perm a = s.mem.perm a :=
    (putWord_perm u1 (s.sp + 16#64) (s.readReg64 (.gpr 25) - 16#64) a).trans (rfl)
  let u3 := plainList3 s
  have c3 : Cursor base calls 100 u3 := by
    refine ⟨c2.live,?_,c2.image⟩
    change u2.pc + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]; rfl
  have a2 : (program base calls).evalInst (.moveWide .W64 .MOVZ (.gpr 17) 520 0) u2 = u3 :=
    rfl
  have e2 : Path base calls u2 [(u2,.moveWide .W64 .MOVZ (.gpr 17) 520 0)] u3 :=
    c2.more rel rfl a2 (.done _)
  let u4 := plainList4 s
  have both3 : Path base calls u3 [(u3,.str .X64 (.gpr 17) (.Offset .sp 0))] u4 ∧
      Cursor base calls 101 u4 :=
    store_dword (j := 101) rel c3 fit (.gpr 17) .sp 0
      (s.sp + 0#64) (520#64) rfl rfl aligned rfl rfl (by
      unfold Memory.canWrite
      rw [same_grant (n := u3.mem) (m := s.mem) (perms1)]
      exact w3) sep3
  have e3 := both3.1
  have c4 := both3.2
  have mem3 : u4.mem = ((s.mem.write64 (s.sp + 16#64) (s.readReg64 (.gpr 25) - 16#64)).write64 (s.sp + 0#64) (520#64)) :=
    putWord_memory u3 (s.sp + 0#64) (520#64) mem1
  have perms3 (a : Addr) : u4.mem.perm a = s.mem.perm a :=
    (putWord_perm u3 (s.sp + 0#64) (520#64) a).trans (perms1 a)
  let u5 := plainList5 s
  have c5 : Cursor base calls 102 u5 := by
    refine ⟨c4.live,?_,c4.image⟩
    change u4.pc + 4#64 = _
    rw [c4.pc,sitePC,BitVec.add_assoc]; rfl
  have a4 : (program base calls).evalInst (.moveWide .W64 .MOVZ (.gpr 17) 24 0) u4 = u5 :=
    rfl
  have e4 : Path base calls u4 [(u4,.moveWide .W64 .MOVZ (.gpr 17) 24 0)] u5 :=
    c4.more rel rfl a4 (.done _)
  let u6 := plainListState s
  have both5 : Path base calls u5 [(u5,.str .X64 (.gpr 17) (.Offset .sp 8))] u6 ∧
      Cursor base calls 103 u6 :=
    store_dword (j := 103) rel c5 fit (.gpr 17) .sp 8
      (s.sp + 8#64) (24#64) rfl rfl aligned rfl rfl (by
      unfold Memory.canWrite
      rw [same_grant (n := u5.mem) (m := s.mem) (perms3)]
      exact w5) sep5
  have e5 := both5.1
  have c6 := both5.2
  have mem5 : u6.mem = (((s.mem.write64 (s.sp + 16#64) (s.readReg64 (.gpr 25) - 16#64)).write64 (s.sp + 0#64) (520#64)).write64 (s.sp + 8#64) (24#64)) :=
    putWord_memory u5 (s.sp + 8#64) (24#64) mem3
  have perms5 (a : Addr) : u6.mem.perm a = s.mem.perm a :=
    (putWord_perm u5 (s.sp + 8#64) (24#64) a).trans (perms3 a)
  exact ⟨e0.append (e1.append (e2.append (e3.append (e4.append (e5))))),c6,rfl,rfl,rfl,mem5,perms5⟩

def maskList1 (s : State) :=
  putWord (s) (s.sp + 536#64) (0#64)
def maskList2 (s : State) :=
  ((maskList1 s).writeReg64 (.gpr 17) (520#64)).advancePC
def maskList3 (s : State) :=
  putWord (maskList2 s) (s.sp + 520#64) (520#64)
def maskList4 (s : State) :=
  ((maskList3 s).writeReg64 (.gpr 17) (24#64)).advancePC
def maskListState (s : State) :=
  putWord (maskList4 s) (s.sp + 528#64) (24#64)

def maskListTrace (s : State) : List (State × Instr) :=
  [(s,.str .X64 .xzr (.Offset .sp 536)),
   (maskList1 s,.moveWide .W64 .MOVZ (.gpr 17) 520 0),
   (maskList2 s,.str .X64 (.gpr 17) (.Offset .sp 520)),
   (maskList3 s,.moveWide .W64 .MOVZ (.gpr 17) 24 0),
   (maskList4 s,.str .X64 (.gpr 17) (.Offset .sp 528))]

theorem maskList_path (rel : Relocations base p calls) (start : Cursor base calls 103 s)
    (fit : Region.Valid ⟨base,624⟩) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 536#64) 8 = true)
    (sep0 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.sp + 536#64) + BitVec.ofNat 64 k))
    (w2 : s.mem.canWrite (s.sp + 520#64) 8 = true)
    (sep2 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.sp + 520#64) + BitVec.ofNat 64 k))
    (w4 : s.mem.canWrite (s.sp + 528#64) 8 = true)
    (sep4 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.sp + 528#64) + BitVec.ofNat 64 k)) :
    let t := maskListState s
    Path base calls s (maskListTrace s) t ∧ Cursor base calls 108 t ∧
    t.readReg64 (.gpr 17) = 24#64 ∧
    t.sp = s.sp ∧ t.mem = (((s.mem.write64 (s.sp + 536#64) (0#64)).write64 (s.sp + 520#64) (520#64)).write64 (s.sp + 528#64) (24#64)) ∧
    ∀ a, t.mem.perm a = s.mem.perm a := by
  let u1 := maskList1 s
  have both0 : Path base calls s [(s,.str .X64 .xzr (.Offset .sp 536))] u1 ∧
      Cursor base calls 104 u1 :=
    store_dword (j := 104) rel start fit .xzr .sp 536
      (s.sp + 536#64) (0#64) rfl rfl aligned rfl rfl w0 sep0
  have e0 := both0.1
  have c1 := both0.2
  have mem0 : u1.mem = (s.mem.write64 (s.sp + 536#64) (0#64)) :=
    putWord_memory s (s.sp + 536#64) (0#64) rfl
  have perms0 (a : Addr) : u1.mem.perm a = s.mem.perm a :=
    (putWord_perm s (s.sp + 536#64) (0#64) a).trans (rfl)
  let u2 := maskList2 s
  have c2 : Cursor base calls 105 u2 := by
    refine ⟨c1.live,?_,c1.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]; rfl
  have a1 : (program base calls).evalInst (.moveWide .W64 .MOVZ (.gpr 17) 520 0) u1 = u2 :=
    rfl
  have e1 : Path base calls u1 [(u1,.moveWide .W64 .MOVZ (.gpr 17) 520 0)] u2 :=
    c1.more rel rfl a1 (.done _)
  let u3 := maskList3 s
  have both2 : Path base calls u2 [(u2,.str .X64 (.gpr 17) (.Offset .sp 520))] u3 ∧
      Cursor base calls 106 u3 :=
    store_dword (j := 106) rel c2 fit (.gpr 17) .sp 520
      (s.sp + 520#64) (520#64) rfl rfl aligned rfl rfl (by
      unfold Memory.canWrite
      rw [same_grant (n := u2.mem) (m := s.mem) (perms0)]
      exact w2) sep2
  have e2 := both2.1
  have c3 := both2.2
  have mem2 : u3.mem = ((s.mem.write64 (s.sp + 536#64) (0#64)).write64 (s.sp + 520#64) (520#64)) :=
    putWord_memory u2 (s.sp + 520#64) (520#64) mem0
  have perms2 (a : Addr) : u3.mem.perm a = s.mem.perm a :=
    (putWord_perm u2 (s.sp + 520#64) (520#64) a).trans (perms0 a)
  let u4 := maskList4 s
  have c4 : Cursor base calls 107 u4 := by
    refine ⟨c3.live,?_,c3.image⟩
    change u3.pc + 4#64 = _
    rw [c3.pc,sitePC,BitVec.add_assoc]; rfl
  have a3 : (program base calls).evalInst (.moveWide .W64 .MOVZ (.gpr 17) 24 0) u3 = u4 :=
    rfl
  have e3 : Path base calls u3 [(u3,.moveWide .W64 .MOVZ (.gpr 17) 24 0)] u4 :=
    c3.more rel rfl a3 (.done _)
  let u5 := maskListState s
  have both4 : Path base calls u4 [(u4,.str .X64 (.gpr 17) (.Offset .sp 528))] u5 ∧
      Cursor base calls 108 u5 :=
    store_dword (j := 108) rel c4 fit (.gpr 17) .sp 528
      (s.sp + 528#64) (24#64) rfl rfl aligned rfl rfl (by
      unfold Memory.canWrite
      rw [same_grant (n := u4.mem) (m := s.mem) (perms2)]
      exact w4) sep4
  have e4 := both4.1
  have c5 := both4.2
  have mem4 : u5.mem = (((s.mem.write64 (s.sp + 536#64) (0#64)).write64 (s.sp + 520#64) (520#64)).write64 (s.sp + 528#64) (24#64)) :=
    putWord_memory u4 (s.sp + 528#64) (24#64) mem2
  have perms4 (a : Addr) : u5.mem.perm a = s.mem.perm a :=
    (putWord_perm u4 (s.sp + 528#64) (24#64) a).trans (perms2 a)
  exact ⟨e0.append (e1.append (e2.append (e3.append (e4)))),c5,rfl,rfl,mem4,perms4⟩

def wireList1 (s : State) :=
  ((s).writeReg64 (.gpr 9) (24#64)).advancePC
def wireList2 (s : State) :=
  putWord (wireList1 s) (s.readReg64 (.gpr 23) + 8#64) (24#64)
def wireListState (s : State) :=
  putWord (wireList2 s) (s.readReg64 (.gpr 23) + 16#64) (s.readReg64 (.gpr 26))

def wireListTrace (s : State) : List (State × Instr) :=
  [(s,.moveWide .W64 .MOVZ (.gpr 9) 24 0),
   (wireList1 s,.str .X64 (.gpr 9) (.Offset (.gpr 23) 8)),
   (wireList2 s,.str .X64 (.gpr 26) (.Offset (.gpr 23) 16))]

theorem wireList_path (rel : Relocations base p calls) (start : Cursor base calls 117 s)
    (fit : Region.Valid ⟨base,624⟩) (aligned : s.spAligned = true)
    (w1 : s.mem.canWrite (s.readReg64 (.gpr 23) + 8#64) 8 = true)
    (sep1 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.readReg64 (.gpr 23) + 8#64) + BitVec.ofNat 64 k))
    (w2 : s.mem.canWrite (s.readReg64 (.gpr 23) + 16#64) 8 = true)
    (sep2 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.readReg64 (.gpr 23) + 16#64) + BitVec.ofNat 64 k)) :
    let t := wireListState s
    Path base calls s (wireListTrace s) t ∧ Cursor base calls 120 t ∧
    t.readReg64 (.gpr 9) = 24#64 ∧
    t.sp = s.sp ∧ t.mem = ((s.mem.write64 (s.readReg64 (.gpr 23) + 8#64) (24#64)).write64 (s.readReg64 (.gpr 23) + 16#64) (s.readReg64 (.gpr 26))) ∧
    ∀ a, t.mem.perm a = s.mem.perm a := by
  let u1 := wireList1 s
  have c1 : Cursor base calls 118 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have a0 : (program base calls).evalInst (.moveWide .W64 .MOVZ (.gpr 9) 24 0) s = u1 :=
    rfl
  have e0 : Path base calls s [(s,.moveWide .W64 .MOVZ (.gpr 9) 24 0)] u1 :=
    start.more rel rfl a0 (.done _)
  let u2 := wireList2 s
  have both1 : Path base calls u1 [(u1,.str .X64 (.gpr 9) (.Offset (.gpr 23) 8))] u2 ∧
      Cursor base calls 119 u2 :=
    store_dword (j := 119) rel c1 fit (.gpr 9) (.gpr 23) 8
      (s.readReg64 (.gpr 23) + 8#64) (24#64) rfl rfl aligned rfl rfl w1 sep1
  have e1 := both1.1
  have c2 := both1.2
  have mem1 : u2.mem = (s.mem.write64 (s.readReg64 (.gpr 23) + 8#64) (24#64)) :=
    putWord_memory u1 (s.readReg64 (.gpr 23) + 8#64) (24#64) rfl
  have perms1 (a : Addr) : u2.mem.perm a = s.mem.perm a :=
    (putWord_perm u1 (s.readReg64 (.gpr 23) + 8#64) (24#64) a).trans (rfl)
  let u3 := wireListState s
  have both2 : Path base calls u2 [(u2,.str .X64 (.gpr 26) (.Offset (.gpr 23) 16))] u3 ∧
      Cursor base calls 120 u3 :=
    store_dword (j := 120) rel c2 fit (.gpr 26) (.gpr 23) 16
      (s.readReg64 (.gpr 23) + 16#64) (s.readReg64 (.gpr 26)) rfl rfl aligned rfl rfl (by
      unfold Memory.canWrite
      rw [same_grant (n := u2.mem) (m := s.mem) (perms1)]
      exact w2) sep2
  have e2 := both2.1
  have c3 := both2.2
  have mem2 : u3.mem = ((s.mem.write64 (s.readReg64 (.gpr 23) + 8#64) (24#64)).write64 (s.readReg64 (.gpr 23) + 16#64) (s.readReg64 (.gpr 26))) :=
    putWord_memory u2 (s.readReg64 (.gpr 23) + 16#64) (s.readReg64 (.gpr 26)) mem1
  have perms2 (a : Addr) : u3.mem.perm a = s.mem.perm a :=
    (putWord_perm u2 (s.readReg64 (.gpr 23) + 16#64) (s.readReg64 (.gpr 26)) a).trans (perms1 a)
  exact ⟨e0.append (e1.append (e2)),c3,rfl,rfl,mem2,perms2⟩

def tailSlotState (s : State) :=
  ((s).writeReg64 (.gpr 27) (s.readReg64 (.gpr 0))).advancePC

def tailSlotTrace (s : State) : List (State × Instr) :=
  [(s,.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0)]

theorem tailSlot_path (rel : Relocations base p calls) (start : Cursor base calls 127 s) :
    let t := tailSlotState s
    Path base calls s (tailSlotTrace s) t ∧ Cursor base calls 128 t ∧
    t.readReg64 (.gpr 27) = s.readReg64 (.gpr 0) ∧
    t.sp = s.sp ∧ t.mem = s.mem := by
  let u1 := tailSlotState s
  have c1 : Cursor base calls 128 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have a0 : (program base calls).evalInst (.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0) s = u1 :=
    Discv5.Action.ARM64.move_gpr base s (.gpr 27) (.gpr 0)
  have e0 : Path base calls s [(s,.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0)] u1 :=
    start.more rel rfl a0 (.done _)
  exact ⟨e0,c1,rfl,rfl,rfl⟩

def cipherList1 (s : State) :=
  ((s).writeReg64 (.gpr 9) (s.sp + 1040#64)).advancePC
def cipherList2 (s : State) :=
  putWord (cipherList1 s) (s.sp + 1040#64 + 16#64) (0#64)
def cipherList3 (s : State) :=
  ((cipherList2 s).writeReg64 (.gpr 17) (1304#64)).advancePC
def cipherList4 (s : State) :=
  putWord (cipherList3 s) (s.sp + 1040#64 + 0#64) (1304#64)
def cipherList5 (s : State) :=
  ((cipherList4 s).writeReg64 (.gpr 17) (24#64)).advancePC
def cipherListState (s : State) :=
  putWord (cipherList5 s) (s.sp + 1040#64 + 8#64) (24#64)

def cipherListTrace (s : State) : List (State × Instr) :=
  [(s,.addSubImm .W64 .ADD (.gpr 9) .sp 1040 false),
   (cipherList1 s,.str .X64 .xzr (.Offset (.gpr 9) 16)),
   (cipherList2 s,.moveWide .W64 .MOVZ (.gpr 17) 1304 0),
   (cipherList3 s,.str .X64 (.gpr 17) (.Offset (.gpr 9) 0)),
   (cipherList4 s,.moveWide .W64 .MOVZ (.gpr 17) 24 0),
   (cipherList5 s,.str .X64 (.gpr 17) (.Offset (.gpr 9) 8))]

theorem cipherList_path (rel : Relocations base p calls) (start : Cursor base calls 130 s)
    (fit : Region.Valid ⟨base,624⟩) (aligned : s.spAligned = true)
    (w1 : s.mem.canWrite (s.sp + 1040#64 + 16#64) 8 = true)
    (sep1 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.sp + 1040#64 + 16#64) + BitVec.ofNat 64 k))
    (w3 : s.mem.canWrite (s.sp + 1040#64 + 0#64) 8 = true)
    (sep3 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.sp + 1040#64 + 0#64) + BitVec.ofNat 64 k))
    (w5 : s.mem.canWrite (s.sp + 1040#64 + 8#64) 8 = true)
    (sep5 : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ ((s.sp + 1040#64 + 8#64) + BitVec.ofNat 64 k)) :
    let t := cipherListState s
    Path base calls s (cipherListTrace s) t ∧ Cursor base calls 136 t ∧
    t.readReg64 (.gpr 9) = s.sp + 1040#64 ∧
    t.readReg64 (.gpr 17) = 24#64 ∧
    t.sp = s.sp ∧ t.mem = (((s.mem.write64 (s.sp + 1040#64 + 16#64) (0#64)).write64 (s.sp + 1040#64 + 0#64) (1304#64)).write64 (s.sp + 1040#64 + 8#64) (24#64)) ∧
    ∀ a, t.mem.perm a = s.mem.perm a := by
  let u1 := cipherList1 s
  have c1 : Cursor base calls 131 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have a0 : (program base calls).evalInst (.addSubImm .W64 .ADD (.gpr 9) .sp 1040 false) s = u1 :=
    Discv5.Bucket.ARM64.add_imm base s (.gpr 9) .sp 1040
  have e0 : Path base calls s [(s,.addSubImm .W64 .ADD (.gpr 9) .sp 1040 false)] u1 :=
    start.more rel rfl a0 (.done _)
  let u2 := cipherList2 s
  have both1 : Path base calls u1 [(u1,.str .X64 .xzr (.Offset (.gpr 9) 16))] u2 ∧
      Cursor base calls 132 u2 :=
    store_dword (j := 132) rel c1 fit .xzr (.gpr 9) 16
      (s.sp + 1040#64 + 16#64) (0#64) rfl rfl aligned rfl rfl w1 sep1
  have e1 := both1.1
  have c2 := both1.2
  have mem1 : u2.mem = (s.mem.write64 (s.sp + 1040#64 + 16#64) (0#64)) :=
    putWord_memory u1 (s.sp + 1040#64 + 16#64) (0#64) rfl
  have perms1 (a : Addr) : u2.mem.perm a = s.mem.perm a :=
    (putWord_perm u1 (s.sp + 1040#64 + 16#64) (0#64) a).trans (rfl)
  let u3 := cipherList3 s
  have c3 : Cursor base calls 133 u3 := by
    refine ⟨c2.live,?_,c2.image⟩
    change u2.pc + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]; rfl
  have a2 : (program base calls).evalInst (.moveWide .W64 .MOVZ (.gpr 17) 1304 0) u2 = u3 :=
    rfl
  have e2 : Path base calls u2 [(u2,.moveWide .W64 .MOVZ (.gpr 17) 1304 0)] u3 :=
    c2.more rel rfl a2 (.done _)
  let u4 := cipherList4 s
  have both3 : Path base calls u3 [(u3,.str .X64 (.gpr 17) (.Offset (.gpr 9) 0))] u4 ∧
      Cursor base calls 134 u4 :=
    store_dword (j := 134) rel c3 fit (.gpr 17) (.gpr 9) 0
      (s.sp + 1040#64 + 0#64) (1304#64) rfl rfl aligned rfl rfl (by
      unfold Memory.canWrite
      rw [same_grant (n := u3.mem) (m := s.mem) (perms1)]
      exact w3) sep3
  have e3 := both3.1
  have c4 := both3.2
  have mem3 : u4.mem = ((s.mem.write64 (s.sp + 1040#64 + 16#64) (0#64)).write64 (s.sp + 1040#64 + 0#64) (1304#64)) :=
    putWord_memory u3 (s.sp + 1040#64 + 0#64) (1304#64) mem1
  have perms3 (a : Addr) : u4.mem.perm a = s.mem.perm a :=
    (putWord_perm u3 (s.sp + 1040#64 + 0#64) (1304#64) a).trans (perms1 a)
  let u5 := cipherList5 s
  have c5 : Cursor base calls 135 u5 := by
    refine ⟨c4.live,?_,c4.image⟩
    change u4.pc + 4#64 = _
    rw [c4.pc,sitePC,BitVec.add_assoc]; rfl
  have a4 : (program base calls).evalInst (.moveWide .W64 .MOVZ (.gpr 17) 24 0) u4 = u5 :=
    rfl
  have e4 : Path base calls u4 [(u4,.moveWide .W64 .MOVZ (.gpr 17) 24 0)] u5 :=
    c4.more rel rfl a4 (.done _)
  let u6 := cipherListState s
  have both5 : Path base calls u5 [(u5,.str .X64 (.gpr 17) (.Offset (.gpr 9) 8))] u6 ∧
      Cursor base calls 136 u6 :=
    store_dword (j := 136) rel c5 fit (.gpr 17) (.gpr 9) 8
      (s.sp + 1040#64 + 8#64) (24#64) rfl rfl aligned rfl rfl (by
      unfold Memory.canWrite
      rw [same_grant (n := u5.mem) (m := s.mem) (perms3)]
      exact w5) sep5
  have e5 := both5.1
  have c6 := both5.2
  have mem5 : u6.mem = (((s.mem.write64 (s.sp + 1040#64 + 16#64) (0#64)).write64 (s.sp + 1040#64 + 0#64) (1304#64)).write64 (s.sp + 1040#64 + 8#64) (24#64)) :=
    putWord_memory u5 (s.sp + 1040#64 + 8#64) (24#64) mem3
  have perms5 (a : Addr) : u6.mem.perm a = s.mem.perm a :=
    (putWord_perm u5 (s.sp + 1040#64 + 8#64) (24#64) a).trans (perms3 a)
  exact ⟨e0.append (e1.append (e2.append (e3.append (e4.append (e5))))),c6,rfl,rfl,rfl,mem5,perms5⟩

end Discv5.PacketEncode.ARM64

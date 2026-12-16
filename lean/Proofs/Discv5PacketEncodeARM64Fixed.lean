import Proofs.Discv5PacketEncodeARM64Entry

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def clearIV1 (s : State) := ((s).writeReg64 (.gpr 27) (s.readReg64 (.gpr 19) + 552#64)).advancePC
def clearIV2 (s : State) := ((clearIV1 s).writeReg64 .x0 (s.readReg64 (.gpr 19) + 552#64)).advancePC
def clearIV3 (s : State) := ((clearIV2 s).writeReg64 .x1 (s.readReg64 (.gpr 19) + 0#64)).advancePC
def clearIVArgs (s : State) := ((clearIV3 s).writeReg64 .x2 (16#64)).advancePC

def clearIVTrace (s : State) : List (State × Instr) :=
  [(s, .addSubImm .W64 .ADD (.gpr 27) (.gpr 19) 552 false),
   (clearIV1 s, .logicalShift .W64 .ORR .x0 .xzr (.gpr 27) .LSL 0),
   (clearIV2 s, .addSubImm .W64 .ADD .x1 (.gpr 19) 0 false),
   (clearIV3 s, .moveWide .W64 .MOVZ .x2 16 0)]

theorem clearIV_path (rel : Relocations base p calls) (start : Cursor base calls 43 s) :
    let t := clearIVArgs s
    Path base calls s (clearIVTrace s) t ∧ Cursor base calls 47 t ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 19) + 552#64 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 19) + 0#64 ∧ t.readReg64 .x2 = 16#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := clearIV1 s
  have c1 : Cursor base calls 44 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.addSubImm .W64 .ADD (.gpr 27) (.gpr 19) 552 false) s = u1 :=
    Discv5.Bucket.ARM64.add_imm base s (.gpr 27) (.gpr 19) 552
  let u2 := clearIV2 s
  have c2 : Cursor base calls 45 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.logicalShift .W64 .ORR .x0 .xzr (.gpr 27) .LSL 0) u1 = u2 :=
    Discv5.Action.ARM64.move_gpr base u1 .x0 (.gpr 27)
  let u3 := clearIV3 s
  have c3 : Cursor base calls 46 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.pc + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 19) 0 false) u2 = u3 :=
    Discv5.Bucket.ARM64.add_imm base u2 .x1 (.gpr 19) 0
  let u4 := clearIVArgs s
  have c4 : Cursor base calls 47 u4 := by
    refine ⟨start.live,?_,start.image⟩
    change u3.pc + 4#64 = _
    rw [c3.pc,sitePC,BitVec.add_assoc]
    rfl
  have e3 : (program base calls).evalInst (.moveWide .W64 .MOVZ .x2 16 0) u3 = u4 :=
    rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (c3.more rel rfl e3 (.done _)))),c4,rfl,rfl,rfl,rfl,rfl⟩

def nonce1 (s : State) := ((s).writeReg64 .x1 (s.readReg64 (.gpr 19) + 16#64)).advancePC
def nonceArgs (s : State) := ((nonce1 s).writeReg64 .x2 (12#64)).advancePC

def nonceTrace (s : State) : List (State × Instr) :=
  [(s, .addSubImm .W64 .ADD .x1 (.gpr 19) 16 false),
   (nonce1 s, .moveWide .W64 .MOVZ .x2 12 0)]

theorem nonce_path (rel : Relocations base p calls) (start : Cursor base calls 56 s) :
    let t := nonceArgs s
    Path base calls s (nonceTrace s) t ∧ Cursor base calls 58 t ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 19) + 16#64 ∧ t.readReg64 .x2 = 12#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := nonce1 s
  have c1 : Cursor base calls 57 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 19) 16 false) s = u1 :=
    Discv5.Bucket.ARM64.add_imm base s .x1 (.gpr 19) 16
  let u2 := nonceArgs s
  have c2 : Cursor base calls 58 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.moveWide .W64 .MOVZ .x2 12 0) u1 = u2 :=
    rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (.done _)),c2,rfl,rfl,rfl,rfl,rfl⟩

def sender1 (s : State) := ((s).writeReg64 .x1 (s.readReg64 (.gpr 19) + 40#64)).advancePC
def senderArgs (s : State) := ((sender1 s).writeReg64 .x2 (32#64)).advancePC

def senderTrace (s : State) : List (State × Instr) :=
  [(s, .addSubImm .W64 .ADD .x1 (.gpr 19) 40 false),
   (sender1 s, .moveWide .W64 .MOVZ .x2 32 0)]

theorem sender_path (rel : Relocations base p calls) (start : Cursor base calls 65 s) :
    let t := senderArgs s
    Path base calls s (senderTrace s) t ∧ Cursor base calls 67 t ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 19) + 40#64 ∧ t.readReg64 .x2 = 32#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := sender1 s
  have c1 : Cursor base calls 66 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 19) 40 false) s = u1 :=
    Discv5.Bucket.ARM64.add_imm base s .x1 (.gpr 19) 40
  let u2 := senderArgs s
  have c2 : Cursor base calls 67 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.moveWide .W64 .MOVZ .x2 32 0) u1 = u2 :=
    rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (.done _)),c2,rfl,rfl,rfl,rfl,rfl⟩

def signature1 (s : State) := ((s).writeReg64 .x1 (s.readReg64 (.gpr 19) + 96#64)).advancePC
def signatureArgs (s : State) := ((signature1 s).writeReg64 .x2 (64#64)).advancePC

def signatureTrace (s : State) : List (State × Instr) :=
  [(s, .addSubImm .W64 .ADD .x1 (.gpr 19) 96 false),
   (signature1 s, .moveWide .W64 .MOVZ .x2 64 0)]

theorem signature_path (rel : Relocations base p calls) (start : Cursor base calls 74 s) :
    let t := signatureArgs s
    Path base calls s (signatureTrace s) t ∧ Cursor base calls 76 t ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 19) + 96#64 ∧ t.readReg64 .x2 = 64#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := signature1 s
  have c1 : Cursor base calls 75 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 19) 96 false) s = u1 :=
    Discv5.Bucket.ARM64.add_imm base s .x1 (.gpr 19) 96
  let u2 := signatureArgs s
  have c2 : Cursor base calls 76 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.moveWide .W64 .MOVZ .x2 64 0) u1 = u2 :=
    rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (.done _)),c2,rfl,rfl,rfl,rfl,rfl⟩

def ephemeral1 (s : State) := ((s).writeReg64 .x1 (s.readReg64 (.gpr 19) + 160#64)).advancePC
def ephemeralArgs (s : State) := ((ephemeral1 s).writeReg64 .x2 (33#64)).advancePC

def ephemeralTrace (s : State) : List (State × Instr) :=
  [(s, .addSubImm .W64 .ADD .x1 (.gpr 19) 160 false),
   (ephemeral1 s, .moveWide .W64 .MOVZ .x2 33 0)]

theorem ephemeral_path (rel : Relocations base p calls) (start : Cursor base calls 77 s) :
    let t := ephemeralArgs s
    Path base calls s (ephemeralTrace s) t ∧ Cursor base calls 79 t ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 19) + 160#64 ∧ t.readReg64 .x2 = 33#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := ephemeral1 s
  have c1 : Cursor base calls 78 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 19) 160 false) s = u1 :=
    Discv5.Bucket.ARM64.add_imm base s .x1 (.gpr 19) 160
  let u2 := ephemeralArgs s
  have c2 : Cursor base calls 79 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.moveWide .W64 .MOVZ .x2 33 0) u1 = u2 :=
    rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (.done _)),c2,rfl,rfl,rfl,rfl,rfl⟩

def idNonce1 (s : State) := ((s).writeReg64 .x1 (s.readReg64 (.gpr 19) + 72#64)).advancePC
def idNonceArgs (s : State) := ((idNonce1 s).writeReg64 .x2 (16#64)).advancePC

def idNonceTrace (s : State) : List (State × Instr) :=
  [(s, .addSubImm .W64 .ADD .x1 (.gpr 19) 72 false),
   (idNonce1 s, .moveWide .W64 .MOVZ .x2 16 0)]

theorem idNonce_path (rel : Relocations base p calls) (start : Cursor base calls 86 s) :
    let t := idNonceArgs s
    Path base calls s (idNonceTrace s) t ∧ Cursor base calls 88 t ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 19) + 72#64 ∧ t.readReg64 .x2 = 16#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := idNonce1 s
  have c1 : Cursor base calls 87 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 19) 72 false) s = u1 :=
    Discv5.Bucket.ARM64.add_imm base s .x1 (.gpr 19) 72
  let u2 := idNonceArgs s
  have c2 : Cursor base calls 88 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.moveWide .W64 .MOVZ .x2 16 0) u1 = u2 :=
    rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (.done _)),c2,rfl,rfl,rfl,rfl,rfl⟩

def wireIV1 (s : State) := ((s).writeReg64 .x0 (s.readReg64 (.gpr 23) + 24#64)).advancePC
def wireIV2 (s : State) := ((wireIV1 s).writeReg64 .x1 (s.readReg64 (.gpr 19) + 0#64)).advancePC
def wireIVArgs (s : State) := ((wireIV2 s).writeReg64 .x2 (16#64)).advancePC

def wireIVTrace (s : State) : List (State × Instr) :=
  [(s, .addSubImm .W64 .ADD .x0 (.gpr 23) 24 false),
   (wireIV1 s, .addSubImm .W64 .ADD .x1 (.gpr 19) 0 false),
   (wireIV2 s, .moveWide .W64 .MOVZ .x2 16 0)]

theorem wireIV_path (rel : Relocations base p calls) (start : Cursor base calls 120 s) :
    let t := wireIVArgs s
    Path base calls s (wireIVTrace s) t ∧ Cursor base calls 123 t ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 23) + 24#64 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 19) + 0#64 ∧ t.readReg64 .x2 = 16#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := wireIV1 s
  have c1 : Cursor base calls 121 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.addSubImm .W64 .ADD .x0 (.gpr 23) 24 false) s = u1 :=
    Discv5.Bucket.ARM64.add_imm base s .x0 (.gpr 23) 24
  let u2 := wireIV2 s
  have c2 : Cursor base calls 122 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 19) 0 false) u1 = u2 :=
    Discv5.Bucket.ARM64.add_imm base u1 .x1 (.gpr 19) 0
  let u3 := wireIVArgs s
  have c3 : Cursor base calls 123 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.pc + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : (program base calls).evalInst (.moveWide .W64 .MOVZ .x2 16 0) u2 = u3 :=
    rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (.done _))),c3,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64

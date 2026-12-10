import Models.Discv5SessionPutARM64
import Models.Discv5CopyARM64
import Requirements.Discv5SessionFindARM64
import Reference.Discv5SessionPut

/-! Independent caller-facing observations for the local session cache.
These definitions state the observable session-cache result and public inputs. -/
namespace Discv5.SessionPut.ExpectedARM64
open Arm64 Discv5.Baseline
open Discv5.SessionFind.ARM64

def selectedAddress (s : State) : Address :=
  slotAddress (table s) (Discv5.SessionPut.selected (slotData s) (request s) (endpointBytes s))

def expectedPayload (s : State) : Discv5.SessionPut.Payload :=
  Discv5.SessionPut.inserted
    (fun i => s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i))
    (fun i => s.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i))
    (fun i => s.mem.read8 (s.readReg64 .x3 + BitVec.ofNat 64 i))
    (fun i => s.mem.read8 (s.readReg64 .x4 + BitVec.ofNat 64 i))
    (s.mem.read64 (s.readReg64 .x0 + 24#64))

def SlotEffect (s t : State) : Prop :=
  t.readReg64 .x0 = selectedAddress s ∧
  Discv5.Copy.ARM64.readBytes t.mem (selectedAddress s) 112 =
    (List.range 112).map (Discv5.SessionPut.payloadByte (expectedPayload s))

def ABI (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧
  t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29) ∧
  ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28) →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

def Frame (s t : State) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a, ¬Discv5.Zero.ARM64.Within (s.sp-96#64) 96 a →
    ¬({base := s.sp-96#64-96#64, size := 96} : Region).Contains a →
    ¬Discv5.Zero.ARM64.Within (selectedAddress s) 112 a →
    t.mem.cells a = s.mem.cells a)

/-- Secret key bytes may vary, except where the same bytes are public inputs. -/
structure PublicInputs (a b : State) : Prop where
  pc : a.pc = b.pc
  sp : a.sp = b.sp
  link : a.readReg64 .lr = b.readReg64 .lr
  x0 : a.readReg64 .x0 = b.readReg64 .x0
  x1 : a.readReg64 .x1 = b.readReg64 .x1
  x2 : a.readReg64 .x2 = b.readReg64 .x2
  x3 : a.readReg64 .x3 = b.readReg64 .x3
  x4 : a.readReg64 .x4 = b.readReg64 .x4
  table : table a = table b
  request : ∀ i < 32, request a i = request b i
  endpoint : ∀ i < 32, endpointBytes a i = endpointBytes b i
  markers : ∀ j < 256, (slotData a j).marker = (slotData b j).marker
  identifier : ∀ j < 256, (slotData a j).marker ≠ 0#64 → ∀ i < 32,
    (slotData a j).identifier i = (slotData b j).identifier i
  recordEndpoint : ∀ j < 256, (slotData a j).marker ≠ 0#64 → ∀ i < 32,
    (slotData a j).endpoint i = (slotData b j).endpoint i

end Discv5.SessionPut.ExpectedARM64

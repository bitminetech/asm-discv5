import Models.Discv5SendPacketRISCV64
import Requirements.Discv5ActionRISCV64
import Requirements.Discv5CopyRISCV64

noncomputable section

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer OrdinaryWordWrite savedGpr)

def callerCode (base : Address) : Region := ⟨base, 124⟩

def Loaded (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

def copyPlacement (p : Placement) : Discv5.Copy.RISCV64.Placement :=
  ⟨p.physical, p.executable, p.writable, p.readable, p.ordinary⟩

def stack (s : Machine) : Region :=
  ⟨Discv5.Bucket.RISCV64.stackPointer s - 112#64, 112⟩

def nestedStack (s : Machine) : Region :=
  ⟨(stack s).base - 112#64, 112⟩

def byteList (s : Machine) : Address := Discv5.Action.RISCV64.argScratch s + 6776#64
def lengthField (s : Machine) : Address := byteList s + 16#64
def packetLength (p : Placement) (s : Machine) : Nat := (mappedBytes (view p s) (lengthField s) 8).toNat
def recordLoan (p : Placement) (s : Machine) : Region := ⟨byteList s + 24#64, packetLength p s⟩
def targetPointer (s : Machine) : Address := (s.regs.get? .x11).getD 0
def targetRegion (s : Machine) : Region := ⟨targetPointer s, 32⟩
def headerLoan (s : Machine) : Region := ⟨lengthField s, 8⟩

def outputRegion (p : Placement) (s : Machine) : Region :=
  ⟨Discv5.Action.RISCV64.output p s, length (packetLength p s)⟩

def countRegion (p : Placement) (s : Machine) : Region :=
  ⟨Discv5.Action.RISCV64.countField p s, 8⟩

structure Inputs (p : Placement) (s : Machine) (destination : Discv5.SendPacket.Destination)
    (padding : Fin 32 → UInt8) (packet : ByteArray) : Prop where
  udp : destination.wellFormed
  endpointBytes : ∀ i : Fin 32,
    (view p s).byteAt (targetPointer s + BitVec.ofNat 64 i.val) = SendPacket.endpointBytes destination padding i
  packetLength : packet.size = SendPacket.RISCV64.packetLength p s
  packetBytes : ∀ i < packet.size, (view p s).byteAt ((recordLoan p s).base + BitVec.ofNat 64 i) = packet[i]!.toBitVec

def expected (p : Placement) (s : Machine) (destination : Discv5.SendPacket.Destination)
    (padding : Fin 32 → UInt8) (packet : ByteArray) : Option Send :=
  reference (Discv5.Action.RISCV64.capacity p s) (Discv5.Action.RISCV64.used p s)
    destination padding packet

def PrivateStack (s : Machine) (a : Address) : Prop :=
  (stack s).Contains a ∨ (nestedStack s).Contains a

def outputPhysical (p : Placement) (s : Machine) (phys : Address) : Prop :=
  ∃ a, ((outputRegion p s).Contains a ∨ (countRegion p s).Contains a) ∧ p.physical a = phys

def privatePhysical (p : Placement) (s : Machine) (phys : Address) : Prop :=
  ∃ a, PrivateStack s a ∧ p.physical a = phys

def Published (p : Placement) (s : Machine) (r : Send) (t : Machine) : Prop :=
  mappedBytes (view p t) (countRegion p s).base 8 = BitVec.ofNat 64 r.reservation.usedAfter ∧
  (∀ i < endpointOffset, (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) = r.reservation.byte i) ∧
  (∀ i : Fin 32, (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 endpointOffset + BitVec.ofNat 64 i.val) =
    endpointBytes r.destination r.padding i) ∧
  mappedBytes (view p t) ((outputRegion p s).base + BitVec.ofNat 64 lengthOffset) 8 = BitVec.ofNat 64 r.packet.size ∧
  (∀ i < r.packet.size, (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 dataOffset + BitVec.ofNat 64 i) =
    r.packet[i]!.toBitVec) ∧
  (∀ i, dataOffset + r.packet.size ≤ i → i < (outputRegion p s).size →
    (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) = 0#8)

def Result (p : Placement) (s t : Machine) (destination : Discv5.SendPacket.Destination) (padding : Fin 32 → UInt8) (packet : ByteArray) : Prop :=
  match expected p s destination padding packet with
  | none => ∀ a, ¬ privatePhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?
  | some record => Published p s record t ∧
      ∀ a, ¬ privatePhysical p s a → ¬ outputPhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?

def TextLoan (base : Address) (a : Address) : Prop :=
  (callerCode base).Contains a ∨ Discv5.Action.RISCV64.TextLoan (actionPC base) a ∨
    (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Contains a

def ReadOnly (p : Placement) (s : Machine) (a : Address) : Prop :=
  (Discv5.Action.RISCV64.scratchLoan s).Contains a ∨ (targetRegion s).Contains a ∨
    (headerLoan s).Contains a ∨ (recordLoan p s).Contains a

def CanWrite (p : Placement) (s : Machine) (a : Address) : Prop :=
  PrivateStack s a ∨ (Discv5.Action.RISCV64.bufferLoan p s).Contains a

def CanRead (p : Placement) (s : Machine) (a : Address) : Prop := ReadOnly p s a ∨ CanWrite p s a

def volatile (r : Register) : Bool :=
  Discv5.Action.RISCV64.volatile r || match r with
    | .x8 | .x9 | .x12 | .x17 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
    | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

/-- Stable ordinary RAM grants for the wrapper and both child calls. Virtual
loans with disjoint roles are also separated by the physical backing. -/
structure Boundary (p : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Kept initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetch : ∀ s, Stable p initial s → ∀ a n, (n = 2 ∨ n = 4) →
    (∀ i < n, TextLoan base (a + BitVec.ofNat 64 i)) →
    ReadAt (view p s) s a (p.physical a) n (.InstructionFetch ())
  readWord : ∀ s, Stable p initial s → ∀ a, (∀ i < 8, CanRead p initial (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → ReadAt (view p s) s a (p.physical a) 8 (.Load .Data)
  readByte : ∀ s, Stable p initial s → ∀ a, CanRead p initial a →
    ReadAt (view p s) s a (p.physical a) 1 (.Load .Data)
  writeWord : ∀ s, Stable p initial s → ∀ a, (∀ i < 8, CanWrite p initial (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → OrdinaryWordWrite s a (p.physical a)
  writeByte : ∀ s, Stable p initial s → ∀ a, CanWrite p initial a →
    Discv5.StoreBE.RISCV64.OrdinaryByteWrite s a (p.physical a)
  readAddress : ∀ s, Stable p initial s → ∀ a, CanRead p initial a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  dataProfile : ∀ s, Stable p initial s → ∃ status mode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  executable : ∀ a, TextLoan base a → p.executable a
  readable : ∀ a, CanRead p initial a → p.readable a
  writable : ∀ a, CanWrite p initial a → p.writable a
  normal : ∀ a, CanWrite p initial a → p.ordinary (p.physical a)
  readNormal : ∀ a, TextLoan base a ∨ ReadOnly p initial a → p.ordinary (p.physical a)
  contiguous : ∀ a, (∀ i < 8, CanWrite p initial (a + BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → ∀ i < 8, p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  readBlind : ∀ a b, TextLoan base a ∨ ReadOnly p initial a → CanWrite p initial b →
    p.physical a ≠ p.physical b
  writeDistinct : ∀ a b, CanWrite p initial a → CanWrite p initial b →
    p.physical a = p.physical b → a = b

structure Entry (p : Placement) (actual : Nat) (s : Machine) (base : Address) : Prop where
  platform : Boundary p s base
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  callerLoaded : Loaded (view p s) base
  actionValid : (Discv5.Action.RISCV64.callerCode (actionPC base)).Valid
  actionLoaded : Discv5.Action.RISCV64.Loaded p s (actionPC base)
  zeroValid : (Discv5.Action.RISCV64.calleeCode (actionPC base)).Valid
  zeroLoaded : Discv5.Zero.RISCV64.CodeLoaded (Discv5.Action.RISCV64.zeroPlacement p) s
    (Discv5.Action.RISCV64.target (actionPC base))
  copyValid : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Valid
  copyLoaded : Discv5.Copy.RISCV64.CodeLoaded (copyPlacement p) (copyPC base) s
  codeBelow : 5696 ≤ base.toNat
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 224 ≤ (stackPointer s).toNat
  stackApart : ∀ a, PrivateStack s a → ¬ TextLoan base a ∧ ¬ ReadOnly p s a ∧
    ¬ (Discv5.Action.RISCV64.bufferLoan p s).Contains a
  bufferApart : ∀ a, (Discv5.Action.RISCV64.bufferLoan p s).Contains a →
    ¬ TextLoan base a ∧ ¬ ReadOnly p s a
  scratchReg : s.regs.get? .x10 = some (Discv5.Action.RISCV64.argScratch s)
  contextValid : (Discv5.Action.RISCV64.argScratch s).toNat + 24 ≤ 2^64
  scratchExtent : (Discv5.Action.RISCV64.argScratch s).toNat + 8080 ≤ 2^64
  cacheLimit : packetLength p s ≤ 1280
  scratchAligned : (Discv5.Action.RISCV64.argScratch s).toNat % 8 = 0
  endpointReg : s.regs.get? .x11 = some (targetPointer s)
  targetValid : (targetRegion s).Valid
  bufferValid : (Region.mk (Discv5.Action.RISCV64.buffer p s) actual).Valid
  bufferAligned : (Discv5.Action.RISCV64.buffer p s).toNat % 8 = 0
  capacityHeader : Discv5.Action.RISCV64.capacity p s = actual
  usedFits : Discv5.Action.bufferHeader + Discv5.Action.RISCV64.used p s ≤ actual
  usedAligned : Discv5.Action.RISCV64.used p s % 8 = 0
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkApart : ¬ TextLoan base (link s) ∧ ¬ CanWrite p s (link s)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value

def Unwritten (p : Placement) (s t : Machine) : Prop :=
  ∀ a, ¬privatePhysical p s a → ¬outputPhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?

end Discv5.SendPacket.RISCV64

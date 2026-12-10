import Models.Discv5SessionPutX86_64
import Reference.Discv5SessionPut

/-! Independent observable cache update and public inputs. The bounded cache
policy is local; pinned EthLib supplies session protocol semantics. -/
namespace Discv5.SessionPut.ExpectedX86_64
open X86 Discv5.Baseline
open Discv5.SessionFind.X86_64

def selectedAddress (s : Cpu) : Address :=
  slotAddress (table s) (Discv5.SessionPut.selected (slotData s) (request s) (endpointBytes s))

def expectedPayload (s : Cpu) : Discv5.SessionPut.Payload :=
  Discv5.SessionPut.inserted
    (fun i => s.mem.read (s.regs.rsi + BitVec.ofNat 64 i))
    (fun i => s.mem.read (s.regs.rdx + BitVec.ofNat 64 i))
    (fun i => s.mem.read (s.regs.rcx + BitVec.ofNat 64 i))
    (fun i => s.mem.read (s.regs.r8 + BitVec.ofNat 64 i))
    (s.mem.readSize .q (s.regs.rdi + 24#64))

def SlotEffect (s t : Cpu) : Prop :=
  t.regs.rax = selectedAddress s ∧
  Discv5.Copy.X86_64.readBytes t.mem (selectedAddress s) 112 =
    (List.range 112).map (Discv5.SessionPut.payloadByte (expectedPayload s))

def ABI (s t : Cpu) : Prop :=
  t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
  t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  (t.xmm, t.mxcsr, t.mmx, t.fsBase, t.gsBase, t.flags.df) =
    (s.xmm, s.mxcsr, s.mmx, s.fsBase, s.gsBase, s.flags.df)

def privateStack (s : Cpu) : Region := ⟨s.regs.rsp - 128#64, 128⟩
def outputSlot (s : Cpu) : Region := ⟨selectedAddress s, 112⟩

def Frame (s t : Cpu) : Prop :=
  ∀ a, ¬(privateStack s).Contains a → ¬(outputSlot s).Contains a → t.mem.read a = s.mem.read a

/-- Secret key sources may overlap public bytes; the public observations held
fixed here determine which paired runs are secret-only perturbations. -/
structure PublicInputs (a b : Cpu) : Prop where
  pc : a.rip = b.rip
  sp : a.regs.rsp = b.regs.rsp
  link : continuation a = continuation b
  scratch : a.regs.rdi = b.regs.rdi
  id : a.regs.rsi = b.regs.rsi
  endpoint : a.regs.rdx = b.regs.rdx
  writeKey : a.regs.rcx = b.regs.rcx
  readKey : a.regs.r8 = b.regs.r8
  table : table a = table b
  request : ∀ i < 32, request a i = request b i
  endpointBytes : ∀ i < 32, endpointBytes a i = endpointBytes b i
  markers : ∀ j < 256, (slotData a j).marker = (slotData b j).marker
  identifier : ∀ j < 256, (slotData a j).marker ≠ 0#64 → ∀ i < 32,
    (slotData a j).identifier i = (slotData b j).identifier i
  recordEndpoint : ∀ j < 256, (slotData a j).marker ≠ 0#64 → ∀ i < 32,
    (slotData a j).endpoint i = (slotData b j).endpoint i

end Discv5.SessionPut.ExpectedX86_64

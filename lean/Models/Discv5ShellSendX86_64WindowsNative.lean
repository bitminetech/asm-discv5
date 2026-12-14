import Models.Discv5ShellSendX86_64WindowsImage
import Models.Discv5ShellSendX86_64Linux
import Models.Discv5ShellNowX86_64Windows

namespace Discv5.ShellSend.X86_64.Windows

open X86
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSend.X86_64.Linux (readBytes)

abbrev Volatile := Discv5.ShellNow.X86_64.Windows.Completion

structure APIs where
  sendto : Val
  lastError : Val
  sendVolatile : Volatile
  errorVolatile : Volatile

def APIs.address (api : APIs) : Import → Val
  | .sendto => api.sendto
  | .lastError => api.lastError

structure SendArguments where
  descriptor : Val
  payload : Val
  size : BitVec 32
  flags : BitVec 32
  destination : Val
  destinationSize : BitVec 32
  deriving DecidableEq

/-- Microsoft x64 places arguments five and six above the native return word
    and the 32-byte register home area. SOCKET is pointer-sized. -/
def arguments (s : Cpu) : SendArguments :=
  ⟨s.regs.rcx, s.regs.rdx, s.regs.r8.truncate 32, s.regs.r9.truncate 32,
    s.mem.readSize .q (s.regs.rsp + 40), (s.mem.readSize .d (s.regs.rsp + 48)).truncate 32⟩

def asRequest (s : Cpu) (socket : Socket) : Request :=
  let call := arguments s
  ⟨UInt64.ofBitVec call.descriptor, socket.identity,
    readBytes s.mem call.destination call.destinationSize.toNat,
    readBytes s.mem call.payload call.size.toNat⟩

def replyRegister : Completion → BitVec 32
  | .accepted count => BitVec.ofNat 32 count
  | .rejected _ => -1

/-- Only EAX is defined by the result. Home slots and volatile state may
    change, including the upper half of RAX. -/
def nativeReturn (v : Volatile) (status : BitVec 32) (s : Cpu) : Cpu :=
  let t := v.finish s
  {t with
    regs := {t.regs with rax := v.rax.extractLsb' 32 32 ++ status}
    mem := v.writeHome s.regs.rsp s.mem}

def APIs.sendReturn (api : APIs) (c : Completion) (s : Cpu) : Cpu :=
  nativeReturn api.sendVolatile (replyRegister c) s

def APIs.errorReturn (api : APIs) (value : UInt32) (s : Cpu) : Cpu :=
  nativeReturn api.errorVolatile value.toBitVec s

def Reads (g : Grants) (p : Val) (n : Nat) : Prop :=
  ∀ i < n, g.readable (p + BitVec.ofNat 64 i) ∧ canonical (p + BitVec.ofNat 64 i) = true

def NativeFrame (g : Grants) (s : Cpu) : Prop :=
  s.regs.rsp.toNat % 16 = 8 ∧ Reads g s.regs.rsp 8 ∧
  (∀ i < 32, let a := s.regs.rsp + 8 + BitVec.ofNat 64 i
    g.writable a ∧ canonical a = true) ∧
  canonical (s.regs.rsp + 8) = true ∧
  g.executable (s.mem.readSize .q s.regs.rsp) ∧ canonical (s.mem.readSize .q s.regs.rsp) = true

def SendPermitted (g : Grants) (s : Cpu) : Prop :=
  let call := arguments s
  NativeFrame g s ∧ Reads g (s.regs.rsp + 40) 12 ∧ call.flags = 0 ∧
  Reads g call.destination call.destinationSize.toNat ∧ Reads g call.payload call.size.toNat

def SendTransition (api : APIs) (g : Grants) (table : DescriptorTable) (socket : Socket)
    (s : Cpu) (c : Completion) (t : Cpu) : Prop :=
  s.ms = none ∧ s.rip = api.sendto ∧ SendPermitted g s ∧
  NativeSend .windows socket .idle table (.outstanding (asRequest s socket)) table ∧
  NativeSend .windows socket (.outstanding (asRequest s socket)) table
    (.completed (asRequest s socket) c) table ∧ t = api.sendReturn c s

def ErrorTransition (api : APIs) (g : Grants) (value : UInt32) (s t : Cpu) : Prop :=
  s.ms = none ∧ s.rip = api.lastError ∧ NativeFrame g s ∧ t = api.errorReturn value s

end Discv5.ShellSend.X86_64.Windows

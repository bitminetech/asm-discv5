import Models.Discv5ShellSendX86_64WindowsImage
import Models.Discv5ShellSendX86_64WindowsNative
import Models.Discv5ShellSockaddrX86_64

namespace Discv5.ShellSend.X86_64.Windows

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

inductive Site where
  | wrapper (i : WrapperSite)
  | thunk (name : Import)
  deriving DecidableEq

def Site.address (base : Val) : Site → Val
  | .thunk name => thunkPC base name
  | .wrapper i => base + BitVec.ofNat 64 windowsOffsets[i.val]!

def Site.bytes : Site → List UInt8
  | .thunk name => thunkImage name
  | .wrapper i => siteBytes i

def Site.instruction : Site → Instr
  | .thunk name => thunkInstr name
  | .wrapper i => siteInstr i

theorem Site.decoded (i : Site) : decodeUser i.bytes = some i.instruction :=
  match i with
  | .thunk name => (imports_decode name).2
  | .wrapper idx => (wrapper_covered idx).1

def fetch (s : Cpu) (i : Site) : List UInt8 :=
  (List.range i.bytes.length).map fun j => UInt8.ofBitVec (s.mem.read (s.rip + BitVec.ofNat 64 j))

def observe (s : Cpu) (instr : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 instr.len
  match instr.op with
  | .bin .cmp sz (.mem address) _ | .mov sz (.reg _) (.mem address) =>
    ⟨s.rip, instr.len, some (address.addr s next, sz.bytes), none⟩
  | .mov sz (.mem address) _ => ⟨s.rip, instr.len, none, some (address.addr s next, sz.bytes)⟩
  | .jmp (.indirect (.mem address)) => ⟨s.rip, instr.len, some (address.addr s next, 8), none⟩
  | .call (.indirect (.mem address)) =>
    ⟨s.rip, instr.len, some (address.addr s next, 8), some (s.regs.rsp - 8, 8)⟩
  | .push _ _ | .call _ => ⟨s.rip, instr.len, none, some (s.regs.rsp - 8, 8)⟩
  | .pop _ _ | .ret => ⟨s.rip, instr.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, instr.len, none, none⟩

inductive Observation where
  | ordinary (access : Access)
  | child (access : Access)
  | send (pc : Val) (call : SendArguments) (stack : Val) (home : List Nat)
  | error (pc stack : Val) (home : List Nat)

inductive Phase where
  | idle
  | accepted
  | errorPending (value : UInt32)
  | errorRead
  deriving DecidableEq

def Phase.reply : Completion → Phase
  | .accepted _ => .accepted
  | .rejected value => .errorPending value

inductive Edge (api : APIs) (g : Grants) (table : DescriptorTable) (socket : Socket)
    (base stop : Val) : Phase → Cpu → List Observation → List (Request × Completion) →
      Phase → Cpu → Prop where
  | instruction (site : Site) {phase s t} :
      s.ms = none → s.rip ≠ stop → s.rip = site.address base →
      fetch s site = site.bytes → step site.instruction s = t →
      Edge api g table socket base stop phase s [.ordinary (observe s site.instruction)] [] phase t
  | child {phase s t trace} :
      s.rip ≠ stop → s.rip = childPC base →
      Discv5.ShellSockaddr.X86_64.Completed .windows (childPC base) (base + 83) s trace t →
      Edge api g table socket base stop phase s (trace.map Observation.child) [] phase t
  | send {s t c} :
      s.rip ≠ stop → SendTransition api g table socket s c t →
      Edge api g table socket base stop .idle s [.send s.rip (arguments s) s.regs.rsp
        (api.sendVolatile.homeWrites.map fun w => w.1.val)]
        [(asRequest s socket, c)] (Phase.reply c) t
  | error {s t value} :
      s.rip ≠ stop → ErrorTransition api g value s t →
      Edge api g table socket base stop (.errorPending value) s [.error s.rip s.regs.rsp
        (api.errorVolatile.homeWrites.map fun w => w.1.val)] []
        .errorRead t

inductive Replay (api : APIs) (g : Grants) (table : DescriptorTable) (socket : Socket)
    (base stop : Val) : Phase → Cpu → List Observation → List (Request × Completion) →
      Phase → Cpu → Prop where
  | empty (phase s) : Replay api g table socket base stop phase s [] [] phase s
  | extend {p q r s t u before after first later} :
      Edge api g table socket base stop p s before first q t →
      Replay api g table socket base stop q t after later r u →
      Replay api g table socket base stop p s (before ++ after) (first ++ later) r u

def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def Finished (api : APIs) (g : Grants) (table : DescriptorTable) (socket : Socket)
    (s t : Cpu) (trace : List Observation) (effects : List (Request × Completion)) : Prop :=
  ∃ p, Replay api g table socket s.rip (continuation s) .idle s trace effects p t ∧
    t.rip = continuation s

end Discv5.ShellSend.X86_64.Windows

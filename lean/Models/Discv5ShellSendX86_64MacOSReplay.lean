import Models.Discv5ShellSendX86_64MacOSImage
import Models.Discv5ShellSendX86_64MacOSNative
import Models.Discv5ShellSockaddrX86_64

namespace Discv5.ShellSend.X86_64.MacOS

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

inductive Site where
  | wrapper (i : WrapperSite)
  deriving DecidableEq

def Site.address (base : Val) : Site → Val
  | .wrapper i => base + BitVec.ofNat 64 eagerOffsets[i.val]!

def Site.bytes : Site → List UInt8
  | .wrapper i => siteBytes i

def Site.instruction : Site → Instr
  | .wrapper i => siteInstr i

theorem Site.decoded (i : Site) : decodeLinked i.bytes = some i.instruction :=
  match i with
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
  | send (pc : Val) (call : SendArguments) (stack : Val)
  | errno (pc threadErrno stack : Val)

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
      Discv5.ShellSockaddr.X86_64.Completed .macos (childPC base) (base + 81) s trace t →
      Edge api g table socket base stop phase s (trace.map Observation.child) [] phase t
  | send {s t c} :
      s.rip ≠ stop → SendTransition api g table socket s (.returns c) (some t) →
      Edge api g table socket base stop .idle s [.send s.rip (arguments s) s.regs.rsp]
        [(asRequest s socket, c)] (Phase.reply c) t
  | errno {s t value} :
      s.rip ≠ stop → ErrnoTransition api g value s t →
      Edge api g table socket base stop (.errorPending value) s [.errno s.rip api.threadErrno s.regs.rsp] []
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

inductive Handoff (api : APIs) (g : Grants) (table : DescriptorTable) (socket : Socket)
    (s : Cpu) : List Observation → Cancellation → Prop where
  | atSend {before trace reason} :
      Replay api g table socket s.rip (continuation s) .idle s trace [] .idle before →
      before.rip ≠ continuation s →
      SendTransition api g table socket before (.handsOff reason) none →
      Handoff api g table socket s (trace ++ [.send before.rip (arguments before) before.regs.rsp]) reason

end Discv5.ShellSend.X86_64.MacOS

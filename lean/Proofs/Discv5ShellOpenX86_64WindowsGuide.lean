import Equal.Discv5ShellSockaddrX86_64Windows
import Equal.Discv5ShellEndpointX86_64Windows
import Proofs.Discv5ShellOpenX86_64WindowsSurface

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows


structure Layout where
  base : Address
  sp : Address
  source : Address
  ctx : Address
  event : Address
  tag : Address
  target : Operation → Val

def layout (ep : UDPEndpoint) (s : Cpu) : Layout :=
  ⟨s.rip, s.regs.rsp, s.regs.rdi, s.regs.rsi, s.regs.rdx, (family ep).toBitVec, api s⟩

def Layout.read (p : Layout) : Nat → Option (Val × Nat)
  | 21 => some (p.source + 8, 8)
  | 37 => some (p.sp - 648 + 184, 2)
  | 40 | 49 | 68 => some (p.ctx + 8, 8)
  | _ => none

def Layout.write (p : Layout) : Nat → Option (Val × Nat)
  | 10 => some (p.event + 0, 8)
  | 11 => some (p.event + 8, 8)
  | 13 | 106 => some (p.event + 16, 8)
  | 14 => some (p.event + 24, 8)
  | 15 => some (p.event + 32, 8)
  | 16 => some (p.event + 40, 8)
  | 17 => some (p.event + 48, 8)
  | 18 | 87 | 95 => some (p.ctx + 0, 8)
  | 19 | 35 | 96 | 105 => some (p.ctx + 16, 8)
  | 22 => some (p.ctx + 8, 8)
  | 51 | 60 => some (p.sp - 648 + 180, 4)
  | 56 => some (p.sp - 648 + 32, 8)
  | 30 | 45 | 57 | 64 | 70 | 74 | 81 | 86 | 89 | 92 | 98 | 100 => some (p.sp - 648 - 8, 8)
  | 77 => some (p.sp - 648 + 176, 4)
  | _ => none

def projected (p : Layout) (i : Slot) : Access :=
  ⟨pcAt p.base i, widths[i.val]!, p.read i.val, p.write i.val⟩

def failed {α} : Reply α → Bool
  | .ok _ => false
  | .error _ => true

def next (p : Layout) (q : Replies) (i : Nat) : Nat :=
  match i with
  | 25 => if p.tag = 4 then 28 else 26
  | 27 => if p.tag ≠ 6 then 106 else 28
  | 32 => if failed q.startup then 33 else 35
  | 34 | 97 => 106
  | 38 => match q.startup with | .ok v => if v = 0x202 then 39 else 100 | .error _ => 100
  | 41 => if p.tag = 4 then 43 else 42
  | 47 => if failed q.socket then 98 else 48
  | 50 => if p.tag ≠ 6 then 60 else 51
  | 59 => if failed q.dual then 89 else 60
  | 66 => if failed q.nonblocking then 89 else 67
  | 76 => if failed q.bind then 89 else 77
  | 83 => if failed q.name then 89 else 84
  | 88 => 107
  | 94 => if q.close.result = 0 then 100 else 95
  | _ => i + 1

def SocketShape (p : Layout) (s : Cpu) : Prop :=
  s.rip = sockaddrBase p.base ∧ s.regs.rdi = p.source ∧ s.regs.rdx = p.sp - 648 + 48 ∧
    s.regs.rsi = p.tag ∧ Discv5.ShellSockaddr.X86_64.tag s = p.tag ∧
    s.regs.rsp = p.sp - 656 ∧ continuation s = p.base + 341

def NameShape (p : Layout) (q : Replies) (s : Cpu) : Prop :=
  s.rip = endpointBase p.base ∧ s.regs.rdi = p.sp - 648 + 48 ∧ s.regs.rsi = p.event + 24 ∧
    s.regs.rsp = p.sp - 656 ∧ continuation s = p.base + 412 ∧
    ∃ addr, q.name = .ok addr ∧ Discv5.ShellEndpoint.X86_64.familyTag .windows s = addr.family ∧
      (addr.family = 10#16 →
        Discv5.ShellEndpoint.X86_64.lowPrefix s =
          ((addr.ipv6Low ||| (addr.ipv6High.truncate 16).zeroExtend 64) == 0#64) ∧
        Discv5.ShellEndpoint.X86_64.mappedTag s = (addr.ipv6High.extractLsb' 16 16 == 65535#16))

def atSite (i : Nat) : Option Operation :=
  match i with
  | 30 => some .startup
  | 45 => some .socket
  | 57 => some .setOption
  | 64 => some .ioctl
  | 74 => some .bind
  | 81 => some .name
  | 89 | 98 => some .lastError
  | 92 => some .close
  | 100 => some .cleanup
  | _ => none

def regular (i : Nat) : Bool := (atSite i).isNone && ![70, 86, 107].contains i

def requestTrace (p : Layout) (flags : Clobbers) (i : Slot) (op : Operation) (receipt : Receipt) :
    List Observation :=
  [.user (projected p i), .thunk (stub op p.base) (iatSlot p.base op),
    .native (p.target op) (p.sp - 656) op receipt.call ((flags op).homeWrites.map (fun x => x.1.val))]

/-- Body trace from the first event store through the instruction preceding
the epilogue. This is a property of the constructed execution witness. -/
inductive Guide (p : Layout) (q : Replies) (flags : Clobbers) :
    Nat → List Observation → List Receipt → Nat → Prop
  | done (i : Nat) : Guide p q flags i [] [] i
  | ordinary {trace effects stop} (i : Slot) (user : regular i.val = true)
      (later : Guide p q flags (next p q i.val) trace effects stop) :
      Guide p q flags i.val (.user (projected p i) :: trace) effects stop
  | native {trace effects stop} (i : Slot) (op : Operation) (receipt : Receipt) (site : atSite i.val = some op)
      (later : Guide p q flags (i.val + 1) trace effects stop) :
      Guide p q flags i.val (requestTrace p flags i op receipt ++ trace) (receipt :: effects) stop
  | sockaddr {trace effects stop g s t events}
      (entry : Discv5.ShellSockaddr.X86_64.Entry .windows g s)
      (shape : SocketShape p s)
      (child : Discv5.ShellSockaddr.X86_64.Completed .windows s.rip (continuation s) s events t)
      (later : Guide p q flags 71 trace effects stop) :
      Guide p q flags 70 (.user (projected p 70) :: events.map .sockaddr ++ trace) effects stop
  | endpoint {trace effects stop g s t events}
      (entry : Discv5.ShellEndpoint.X86_64.Entry .windows g s)
      (shape : NameShape p q s)
      (child : Discv5.ShellEndpoint.X86_64.Completed .windows s.rip (continuation s) s events t)
      (later : Guide p q flags 87 trace effects stop) :
      Guide p q flags 86 (.user (projected p 86) :: events.map .endpoint ++ trace) effects stop

theorem Guide.append {p q flags a b d tr other log more} (left : Guide p q flags a tr log b)
    (right : Guide p q flags b other more d) : Guide p q flags a (tr ++ other) (log ++ more) d := by
  induction left with
  | done => exact right
  | ordinary slot user _ ih => exact .ordinary slot user (ih right)
  | native slot op record site _ ih =>
    simpa only [List.cons_append, List.append_assoc] using Guide.native slot op record site (ih right)
  | sockaddr entry shape child _ ih =>
    simpa only [List.cons_append, List.append_assoc] using Guide.sockaddr entry shape child (ih right)
  | endpoint entry shape child _ ih =>
    simpa only [List.cons_append, List.append_assoc] using Guide.endpoint entry shape child (ih right)

end Discv5.ShellOpen.X86_64.Windows

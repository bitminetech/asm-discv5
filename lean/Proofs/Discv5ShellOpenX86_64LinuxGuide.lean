import Equal.Discv5ShellSockaddrX86_64Linux
import Equal.Discv5ShellEndpointX86_64Linux
import Proofs.Discv5ShellOpenX86_64LinuxSurface

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux


structure Layout where
  base : Address
  sp : Address
  source : Address
  ctx : Address
  event : Address
  tag : Address

def layout (ep : UDPEndpoint) (s : Cpu) : Layout :=
  ⟨s.rip, s.regs.rsp, s.regs.rdi, s.regs.rsi, s.regs.rdx, (family ep).toBitVec⟩

def Layout.read (p : Layout) : Nat → Option (Val × Nat)
  | 20 => some (p.source + 8, 8)
  | 36 | 49 => some (p.ctx + 8, 8)
  | _ => none

def Layout.write (p : Layout) : Nat → Option (Val × Nat)
  | 10 => some (p.event + 0, 8)
  | 11 => some (p.event + 8, 8)
  | 13 | 80 => some (p.event + 16, 8)
  | 14 => some (p.event + 24, 8)
  | 15 => some (p.event + 32, 8)
  | 16 => some (p.event + 40, 8)
  | 17 => some (p.event + 48, 8)
  | 18 | 70 => some (p.ctx + 0, 8)
  | 21 => some (p.ctx + 8, 8)
  | 38 => some (p.sp - 200 + 132, 4)
  | 51 | 69 => some (p.sp - 200 - 8, 8)
  | 59 => some (p.sp - 200 + 128, 4)
  | _ => none

def projected (p : Layout) (i : Slot) : Access :=
  ⟨pcAt p.base i, widths[i.val]!, p.read i.val, p.write i.val⟩

def failed {α} : Reply α → Bool
  | .ok _ => false
  | .error _ => true

def next (p : Layout) (q : Replies) (i : Nat) : Nat :=
  match i with
  | 25 => if p.tag = 4 then 29 else 26
  | 28 => if p.tag ≠ 6 then 80 else 29
  | 34 => if failed q.socket then 78 else 35
  | 37 => if p.tag ≠ 6 then 48 else 38
  | 47 => if failed q.dual then 72 else 48
  | 58 => if failed q.bind then 72 else 59
  | 66 => if failed q.name then 72 else 67
  | 71 => 81
  | 77 => 80
  | _ => i + 1

def SocketShape (p : Layout) (s : Cpu) : Prop :=
  s.rip = sockaddrBase p.base ∧ s.regs.rdi = p.source ∧ s.regs.rdx = p.sp - 200 ∧
    s.regs.rsi = p.tag ∧ Discv5.ShellSockaddr.X86_64.tag s = p.tag ∧
    s.regs.rsp = p.sp - 208 ∧ continuation s = p.base + 229

def NameShape (p : Layout) (q : Replies) (s : Cpu) : Prop :=
  s.rip = endpointBase p.base ∧ s.regs.rdi = p.sp - 200 ∧ s.regs.rsi = p.event + 24 ∧
    s.regs.rsp = p.sp - 208 ∧ continuation s = p.base + 306 ∧
    ∃ addr, q.name = .ok addr ∧ Discv5.ShellEndpoint.X86_64.familyTag .linux s = addr.family ∧
      (addr.family = 10#16 →
        Discv5.ShellEndpoint.X86_64.lowPrefix s =
          ((addr.ipv6Low ||| (addr.ipv6High.truncate 16).zeroExtend 64) == 0#64) ∧
        Discv5.ShellEndpoint.X86_64.mappedTag s = (addr.ipv6High.extractLsb' 16 16 == 65535#16))

def regular (i : Nat) : Bool :=
  ![32, 45, 51, 56, 64, 69, 76, 81].contains i

def syscall (i : Nat) : Bool := [32, 45, 56, 64, 76].contains i

/-- Body trace from the first event store through the instruction preceding
the epilogue. This is a property of the constructed execution witness. -/
inductive Guide (p : Layout) (q : Replies) :
    Nat → List Observation → List Receipt → Nat → Prop
  | done (i : Nat) : Guide p q i [] [] i
  | ordinary {trace effects stop} (i : Slot) (user : regular i.val = true)
      (later : Guide p q (next p q i.val) trace effects stop) :
      Guide p q i.val (.user (projected p i) :: trace) effects stop
  | trap {trace effects stop} (i : Slot) (receipt : Receipt) (native : syscall i.val = true)
      (later : Guide p q (i.val + 1) trace effects stop) :
      Guide p q i.val (.trap (pcAt p.base i) receipt.call :: trace) (receipt :: effects) stop
  | sockaddr {trace effects stop g s t events}
      (entry : Discv5.ShellSockaddr.X86_64.Entry .linux g s)
      (shape : SocketShape p s)
      (child : Discv5.ShellSockaddr.X86_64.Completed .linux s.rip (continuation s) s events t)
      (later : Guide p q 52 trace effects stop) :
      Guide p q 51 (.user (projected p 51) :: events.map .sockaddr ++ trace) effects stop
  | endpoint {trace effects stop g s t events}
      (entry : Discv5.ShellEndpoint.X86_64.Entry .linux g s)
      (shape : NameShape p q s)
      (child : Discv5.ShellEndpoint.X86_64.Completed .linux s.rip (continuation s) s events t)
      (later : Guide p q 70 trace effects stop) :
      Guide p q 69 (.user (projected p 69) :: events.map .endpoint ++ trace) effects stop

theorem Guide.append {p q a b d tr other log more} (left : Guide p q a tr log b)
    (right : Guide p q b other more d) : Guide p q a (tr ++ other) (log ++ more) d := by
  induction left with
  | done => exact right
  | ordinary slot user _ ih => exact .ordinary slot user (ih right)
  | trap slot record trap _ ih => exact .trap slot record trap (ih right)
  | sockaddr entry shape child _ ih =>
    simpa only [List.cons_append, List.append_assoc] using Guide.sockaddr entry shape child (ih right)
  | endpoint entry shape child _ ih =>
    simpa only [List.cons_append, List.append_assoc] using Guide.endpoint entry shape child (ih right)

end Discv5.ShellOpen.X86_64.Linux

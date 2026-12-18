import Equal.Discv5ShellSockaddrX86_64MacOS
import Equal.Discv5ShellEndpointX86_64MacOS
import Proofs.Discv5ShellOpenX86_64MacOSSurface

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS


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
  | 22 => some (p.source + 8, 8)
  | 70 | 74 => some (host.tls, 4)
  | 37 | 49 => some (p.ctx + 8, 8)
  | _ => none

def Layout.write (p : Layout) : Nat → Option (Val × Nat)
  | 10 => some (p.event + 0, 8)
  | 11 => some (p.event + 8, 8)
  | 13 | 75 => some (p.event + 16, 8)
  | 14 => some (p.event + 24, 8)
  | 15 => some (p.event + 32, 8)
  | 16 => some (p.event + 40, 8)
  | 17 => some (p.event + 48, 8)
  | 19 | 68 => some (p.ctx + 0, 8)
  | 23 => some (p.ctx + 8, 8)
  | 39 => some (p.sp - 200 + 132, 4)
  | 20 | 33 | 45 | 51 | 55 | 62 | 67 | 72 => some (p.sp - 200 - 8, 8)
  | 58 => some (p.sp - 200 + 128, 4)
  | _ => none

def projected (p : Layout) (i : Slot) : Access :=
  ⟨pcAt p.base i, widths[i.val]!, p.read i.val, p.write i.val⟩

def failed {α} : Reply α → Bool
  | .ok _ => false
  | .error _ => true

def next (p : Layout) (q : Replies) (i : Nat) : Nat :=
  match i with
  | 27 => if p.tag = 4 then 31 else 28
  | 30 => if p.tag ≠ 6 then 75 else 31
  | 35 => if failed q.socket then 74 else 36
  | 38 => if p.tag ≠ 6 then 48 else 39
  | 47 => if failed q.dual then 70 else 48
  | 57 => if failed q.bind then 70 else 58
  | 64 => if failed q.name then 70 else 65
  | 69 => 76
  | 73 => 75
  | _ => i + 1

def SocketShape (p : Layout) (s : Cpu) : Prop :=
  s.rip = sockaddrBase p.base ∧ s.regs.rdi = p.source ∧ s.regs.rdx = p.sp - 200 ∧
    s.regs.rsi = p.tag ∧ Discv5.ShellSockaddr.X86_64.tag s = p.tag ∧
    s.regs.rsp = p.sp - 208 ∧ continuation s = p.base + 221

def NameShape (p : Layout) (q : Replies) (s : Cpu) : Prop :=
  s.rip = endpointBase p.base ∧ s.regs.rdi = p.sp - 200 ∧ s.regs.rsi = p.event + 24 ∧
    s.regs.rsp = p.sp - 208 ∧ continuation s = p.base + 285 ∧
    ∃ addr, q.name = .ok addr ∧ Discv5.ShellEndpoint.X86_64.familyTag .macos s = addr.family ∧
      (addr.family = 10#16 →
        Discv5.ShellEndpoint.X86_64.lowPrefix s =
          ((addr.ipv6Low ||| (addr.ipv6High.truncate 16).zeroExtend 64) == 0#64) ∧
        Discv5.ShellEndpoint.X86_64.mappedTag s = (addr.ipv6High.extractLsb' 16 16 == 65535#16))

def callSite : Operation → Slot
  | .errnoAddress => 20
  | .socket => 33
  | .setOption => 45
  | .bind => 55
  | .name => 62
  | .close => 72

def linkSlot : Operation → Slot
  | .errnoAddress => 21
  | .socket => 34
  | .setOption => 46
  | .bind => 56
  | .name => 63
  | .close => 73

def regular (i : Nat) : Bool :=
  ![20, 33, 45, 51, 55, 62, 67, 72, 76].contains i

def dispatchTrace (base sp : Val) (op : Operation) : List Observation :=
  let h := helper base op
  let r := resolverCode base
  [.loader ⟨stub base op, 6, some (pointer base op,8), none⟩] ++
    if host.unresolved op then
      [.loader ⟨h,5,none,some (sp-216,8)⟩, .loader ⟨h+5,5,none,none⟩,
       .loader ⟨r,7,none,none⟩, .loader ⟨r+7,2,none,some (sp-224,8)⟩,
       .loader ⟨r+9,6,some (resolverSlot base,8),none⟩,
       .resolve host.resolver (sp-224) (pointer base op) (key base) (route .pinned op).index]
    else []

def requestTrace (p : Layout) (op : Operation) (call : Call) : List Observation :=
  .user (projected p (callSite op)) :: dispatchTrace p.base p.sp op ++
    [.native (host.exportPC op) (p.sp-208) host.tls op call]

/-- Body trace from the first event store through the instruction preceding
the epilogue. This is a property of the constructed execution witness. -/
inductive Guide (p : Layout) (q : Replies) :
    Nat → List Observation → List Receipt → Nat → Prop
  | done (i : Nat) : Guide p q i [] [] i
  | ordinary {trace effects stop} (i : Slot) (user : regular i.val = true)
      (later : Guide p q (next p q i.val) trace effects stop) :
      Guide p q i.val (.user (projected p i) :: trace) effects stop
  | native {trace effects stop} (op : Operation) (receipt : Receipt)
      (later : Guide p q (linkSlot op).val trace effects stop) :
      Guide p q (callSite op).val (requestTrace p op receipt.call ++ trace) (receipt :: effects) stop
  | sockaddr {trace effects stop g s t events}
      (entry : Discv5.ShellSockaddr.X86_64.Entry .macos g s)
      (shape : SocketShape p s)
      (child : Discv5.ShellSockaddr.X86_64.Completed .macos s.rip (continuation s) s events t)
      (later : Guide p q 52 trace effects stop) :
      Guide p q 51 (.user (projected p 51) :: events.map .sockaddr ++ trace) effects stop
  | endpoint {trace effects stop g s t events}
      (entry : Discv5.ShellEndpoint.X86_64.Entry .macos g s)
      (shape : NameShape p q s)
      (child : Discv5.ShellEndpoint.X86_64.Completed .macos s.rip (continuation s) s events t)
      (later : Guide p q 68 trace effects stop) :
      Guide p q 67 (.user (projected p 67) :: events.map .endpoint ++ trace) effects stop

theorem Guide.append {p q a b d tr other log more} (left : Guide p q a tr log b)
    (right : Guide p q b other more d) : Guide p q a (tr ++ other) (log ++ more) d := by
  induction left with
  | done => exact right
  | ordinary slot user _ ih => exact .ordinary slot user (ih right)
  | native op record _ ih =>
    simpa only [List.append_assoc,List.cons_append] using Guide.native op record (ih right)
  | sockaddr entry shape child _ ih =>
    simpa only [List.cons_append, List.append_assoc] using Guide.sockaddr entry shape child (ih right)
  | endpoint entry shape child _ ih =>
    simpa only [List.cons_append, List.append_assoc] using Guide.endpoint entry shape child (ih right)

end Discv5.ShellOpen.X86_64.MacOS

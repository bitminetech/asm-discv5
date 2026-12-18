import Proofs.Discv5ShellOpenRISCV64LinuxPeer

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

theorem Replay.append {c : Exchange} {place : Placement} {initial s t u : Machine}
    {first second : List Observation} {pre post : List Receipt}
    (a : Replay place c initial s first pre t)
    (b : Replay place c initial t second post u) :
    Replay place c initial s (first ++ second) (pre ++ post) u := by
  induction a with
  | done => exact b
  | ordinary site actual notTrap granted step _ ih =>
    exact .ordinary site actual notTrap granted step (ih b)
  | sockaddr childPlace linked start live returnPC checked source target child _ ih =>
    simpa only [List.append_assoc] using
      Replay.sockaddr childPlace linked start live returnPC checked source target child (ih b)
  | endpoint childPlace linked start live returnPC checked source target child _ ih =>
    simpa only [List.append_assoc] using
      Replay.endpoint childPlace linked start live returnPC checked source target child (ih b)
  | trap site actual op offset isTrap grant trap _ ih =>
    exact .trap site actual op offset isTrap grant trap (ih b)

structure Layout where
  base : Address
  stack : Address
  source : Address
  ctx : Address
  event : Address
  stop : Address
  family : Address

def layout (ep : UDPEndpoint) (s : Machine) : Layout :=
  ⟨pc s, localBase s, (input s).base, (context s).base, (eventStorage s).base,
    link s, (family ep).toBitVec⟩

/-- Only the address bases, link, family and public syscall result words
are needed for the next instruction and data addresses. -/
def control (p : Layout) (q : Replies) (slot : Slot) : Registers
  | .stack => p.stack
  | .ra => p.stop
  | .s1 => p.source
  | .s2 => p.ctx
  | .s3 => p.event
  | .t0 => p.family
  | .t1 => if slot.val = 27 then 4 else 6
  | .t6 => -4095
  | .a0 => returned q (match slot.val with
      | 37 => .socket
      | 52 => .setOption
      | 64 => .bind
      | _ => .name)
  | _ => 0

def Located (op : Local) (rf pub : Registers) : Prop :=
  match op with
  | .load64 _ src _ | .store _ src _ _ => rf src = pub src
  | .mul _ _ _ | .div _ _ _ | .rem _ _ _ => False
  | _ => True

def projected (p : Layout) (q : Replies) (slot : Slot) : Observation :=
  let instr := operation slot
  let rf := control p q slot
  let atPC := sitePC p.base slot
  .user atPC (granulesAt atPC (siteAt slot).encoding)
    ((instr.readAddress rf).map (·, 8)) (instr.writeAddress rf) none

theorem projectedAccess {rf pub : Registers} {s : Machine} (agreesRF : agrees s rf)
    {op : Local} (shape : Located op rf pub) :
    accesses op.lower s = ((op.readAddress pub).map (·, 8), op.writeAddress pub) ∧
      operands op.lower s = none := by
  cases op <;> try exact ⟨rfl, rfl⟩
  all_goals try contradiction
  case load64 dst src imm =>
    simp only [Located] at shape
    simp only [Local.lower, Local.readAddress, Local.writeAddress, accesses, operands,
      readGPR_known agreesRF, shape, Option.map_some]
    exact ⟨rfl, trivial⟩
  case store src dst imm w =>
    simp only [Located] at shape
    simp only [Local.lower, Local.readAddress, Local.writeAddress, accesses, operands,
      readGPR_known agreesRF, shape]
    exact ⟨rfl, trivial⟩

theorem projectedStep {rf : Registers} {s : Machine} {p : Layout} {q : Replies} {slot : Slot}
    (known : agrees s rf) (atPC : s.regs.get? .PC = some (sitePC p.base slot))
    (shape : Located (operation slot) rf (control p q slot)) :
    localObservation slot s = projected p q slot := by
  obtain ⟨addresses, arithmetic⟩ := projectedAccess known shape
  rw [operationPinned] at addresses arithmetic
  have curr : pc s = sitePC p.base slot := by simp [pc, atPC]
  simp only [localObservation, projected, curr, addresses, arithmetic]

def SocketShape (p : Layout) (place : Discv5.ShellSockaddr.RISCV64.Linux.Placement) (s : Machine) : Prop :=
  let addr := Discv5.ShellSockaddr.RISCV64.Linux.source s
  pc s = sockaddrBase p.base ∧ link s = p.base + 164 ∧ addr = p.source ∧
    Discv5.ShellSockaddr.RISCV64.Linux.destination s = p.stack + 64 ∧
    Discv5.ShellSockaddr.RISCV64.Linux.socketFamily s = p.family ∧
    (Discv5.ShellSockaddr.RISCV64.Linux.fields place.mapping addr).family = p.family

def NameShape (p : Layout) (q : Replies) (place : Discv5.ShellEndpoint.LinuxRISCV64.Placement)
    (s : Machine) : Prop :=
  let addr := Discv5.ShellEndpoint.LinuxRISCV64.source s
  let fields := Discv5.ShellEndpoint.LinuxRISCV64.fields place.mapping addr
  pc s = endpointBase p.base ∧ link s = p.base + 224 ∧ addr = p.stack + 64 ∧
    Discv5.ShellEndpoint.LinuxRISCV64.destination s = p.event + 24 ∧
    ∃ v, q.name = .ok v ∧ fields.family = v.family ∧
      (v.family = 10#16 → fields.ipv6Low = v.ipv6Low ∧ fields.ipv6High = v.ipv6High)

inductive Guide (p : Layout) (q : Replies) :
    Address → List Observation → List Receipt → Address → Prop
  | done (a) : Guide p q a [] [] a
  | ordinary {trace effects stop} (slot : Slot)
      (ordinary : (siteAt slot).instr ≠ .ECALL ()) (live : sitePC p.base slot ≠ p.stop)
      (later : Guide p q (nextPC p.base slot (control p q slot)) trace effects stop) :
      Guide p q (sitePC p.base slot) (projected p q slot :: trace) effects stop
  | trap {trace effects stop} (slot : Slot) (receipt : Receipt)
      (trap : (siteAt slot).instr = .ECALL ()) (live : sitePC p.base slot ≠ p.stop)
      (later : Guide p q (sitePC p.base slot + 4) trace effects stop) :
      Guide p q (sitePC p.base slot)
        (.trap (sitePC p.base slot) (granulesAt (sitePC p.base slot) (siteAt slot).encoding)
          receipt.call :: trace) (receipt :: effects) stop
  | sockaddr {trace effects stop place s t events}
      (live : sockaddrBase p.base ≠ p.stop)
      (entry : Discv5.ShellSockaddr.RISCV64.Linux.Entry place s)
      (shape : SocketShape p place s)
      (child : Discv5.ShellSockaddr.RISCV64.Linux.Completed s t events)
      (later : Guide p q (p.base + 164) trace effects stop) :
      Guide p q (sockaddrBase p.base) (events.map .sockaddr ++ trace) effects stop
  | endpoint {trace effects stop place s t events}
      (live : endpointBase p.base ≠ p.stop)
      (entry : Discv5.ShellEndpoint.LinuxRISCV64.Entry place s)
      (shape : NameShape p q place s)
      (child : Discv5.ShellEndpoint.LinuxRISCV64.Completed s t events)
      (later : Guide p q (p.base + 224) trace effects stop) :
      Guide p q (endpointBase p.base) (events.map .endpoint ++ trace) effects stop

theorem Guide.append {p q a b d tr other log more} (left : Guide p q a tr log b)
    (right : Guide p q b other more d) : Guide p q a (tr ++ other) (log ++ more) d := by
  induction left with
  | done => exact right
  | ordinary slot normal live _ ih => exact .ordinary slot normal live (ih right)
  | trap slot record trap live _ ih => exact .trap slot record trap live (ih right)
  | sockaddr live entry shape child _ ih =>
    simpa only [List.append_assoc] using Guide.sockaddr live entry shape child (ih right)
  | endpoint live entry shape child _ ih =>
    simpa only [List.append_assoc] using Guide.endpoint live entry shape child (ih right)

end Discv5.ShellOpen.RISCV64.Linux

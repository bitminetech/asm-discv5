import Models.Discv5ShellOpenRISCV64LinuxImage
import Models.Discv5ShellReceiveRISCV64LinuxReplay
import Requirements.Discv5ShellSockaddrRISCV64Linux
import Models.Discv5ShellOpenLinux

noncomputable section

namespace Discv5.ShellOpen.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link userEnvCall)

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire)

def sockaddrBase (base : Address) : Address := base - 432
def endpointBase (base : Address) : Address := base - 288
def code (s : Machine) : Region := ⟨pc s, executableExtent⟩
def sockaddrCode (s : Machine) : Region := ⟨sockaddrBase (pc s), 144⟩
def endpointCode (s : Machine) : Region := ⟨endpointBase (pc s), 140⟩
def localBase (s : Machine) : Address := sp s - 208
def frame (s : Machine) : Region := ⟨localBase s, 208⟩
def input (s : Machine) : Region := ⟨(s.regs.get? .x10).getD 0, 32⟩
def context (s : Machine) : Region := ⟨(s.regs.get? .x11).getD 0, 64⟩
def eventStorage (s : Machine) : Region := ⟨(s.regs.get? .x12).getD 0, 56⟩
def scratch (s : Machine) : Scratch := ⟨localBase s + 64, localBase s + 192, localBase s + 196⟩

def executableRegions (s : Machine) : List Region := [code s, sockaddrCode s, endpointCode s]
def readableRegions (s : Machine) : List Region := [frame s, context s, input s]
def writableRegions (s : Machine) : List Region := [frame s, context s, eventStorage s]

def readLoan (place : Placement) (owner : Machine) (a : Address) (n : Nat) : Prop :=
  ∀ i < n, let b := a + BitVec.ofNat 64 i
    inRegions (readableRegions owner) b ∧ place.mapping.readable b ∧ place.ordinary (place.backing b)

def writeLoan (place : Placement) (owner : Machine) (a : Address) (n : Nat) : Prop :=
  ∀ i < n, let b := a + BitVec.ofNat 64 i
    inRegions (writableRegions owner) b ∧ place.writable b ∧ place.ordinary (place.backing b)

def sockaddrPlacement (place : Placement) (s : Machine) : Discv5.ShellSockaddr.RISCV64.Linux.Placement :=
  ⟨memoryView place s, place.backing, place.ordinary, place.writable⟩

def trapOffset : Operation → Nat
  | .socket => 98
  | .setOption => 140
  | .bind => 174
  | .name => 202
  | .close => 240

def arguments (place : Placement) (s : Machine) : Operation → Call
  | .socket => .socket (readGPR s (r 17)) (readGPR s (r 10)) (readGPR s (r 11)) (readGPR s (r 12))
  | .setOption => .setOption (readGPR s (r 17)) (readGPR s (r 10)) (readGPR s (r 11))
      (readGPR s (r 12)) (readGPR s (r 13)) (readGPR s (r 14))
      (mappedBytes (memoryView place s) (readGPR s (r 13)) 4)
  | .bind => .bind (readGPR s (r 17)) (readGPR s (r 10)) (readGPR s (r 11)) (readGPR s (r 12))
      ((List.range (readGPR s (r 12)).toNat).map fun i =>
        UInt8.ofBitVec ((memoryView place s).byteAt (readGPR s (r 11) + BitVec.ofNat 64 i)))
  | .name => .name (readGPR s (r 17)) (readGPR s (r 10)) (readGPR s (r 11)) (readGPR s (r 12))
      (mappedBytes (memoryView place s) (readGPR s (r 12)) 4)
  | .close => .close (readGPR s (r 17)) (readGPR s (r 10))

def trapLoan (place : Placement) (owner s : Machine) : Operation → Prop
  | .socket | .close => True
  | .setOption => readLoan place owner (readGPR s (r 13)) 4
  | .bind => readLoan place owner (readGPR s (r 11)) (readGPR s (r 12)).toNat
  | .name => writeLoan place owner (readGPR s (r 11)) 128 ∧
      readLoan place owner (readGPR s (r 12)) 4 ∧ writeLoan place owner (readGPR s (r 12)) 4

def applyWrites (place : Placement) (m : RAM) (addr len : Address) (w : Writes) : RAM :=
  storePartial place (storePartial place m addr w.address) len w.length

def resume (place : Placement) (s trapped : Machine) (c : Exchange) (op : Operation) : Machine :=
  complete trapped (pc s + 4) (returned c.replies op)
    (applyWrites place s.mem (readGPR s (r 11)) (readGPR s (r 12)) (changes c op))

def observed (place : Placement) (s : Machine) (c : Exchange) (op : Operation) : Receipt :=
  ⟨arguments place s op, returned c.replies op, changes c op⟩

inductive Observation
  | user (pc : Address) (fetches : List (Address × Nat)) (read write : Option (Address × Nat))
      (arithmetic : Option (Address × Address))
  | sockaddr (event : Discv5.ShellSockaddr.RISCV64.Linux.Observation)
  | endpoint (event : EndpointObservation)
  | trap (pc : Address) (fetches : List (Address × Nat)) (call : Call)

def currentAt (owner s : Machine) (i : Site) : Prop :=
  i ∈ sites ∧ s.regs.get? .PC = some (pc owner + BitVec.ofNat 64 i.offset) ∧ pc s ≠ link owner ∧
    (fetch ()).run s = .ok i.encoding.fetchResult s ∧
    i.encoding.decode.run s = .ok i.instr s

def userLoan (place : Placement) (owner s : Machine) (i : Site) : Prop :=
  ((accesses i.scalar s).1.elim True (fun (a, n) => readLoan place owner a n)) ∧
  ((accesses i.scalar s).2.elim True (fun (a, n) => writeLoan place owner a n))

inductive Replay (place : Placement) (c : Exchange) (owner : Machine) :
    Machine → List Observation → List Receipt → Machine → Prop
  | done (s : Machine) : Replay place c owner s [] [] s
  | ordinary {s t final trace effects} (i : Site) (actual : currentAt owner s i)
      (notTrap : i.instr ≠ .ECALL ()) (granted : userLoan place owner s i)
      (step : (retire i.encoding.width i.instr).run s = .ok true t)
      (later : Replay place c owner t trace effects final) :
      Replay place c owner s
        (.user (pc s) (granulesAt (pc s) i.encoding) (accesses i.scalar s).1 (accesses i.scalar s).2
          (operands i.scalar s) :: trace) effects final
  | sockaddr {s t final trace effects calls}
      (childPlace : Discv5.ShellSockaddr.RISCV64.Linux.Placement)
      (linked : childPlace = sockaddrPlacement place s)
      (start : pc s = sockaddrBase (pc owner)) (live : pc s ≠ link owner)
      (returnPC : link s = pc owner + 164)
      (checked : Discv5.ShellSockaddr.RISCV64.Linux.Entry childPlace s)
      (source : readLoan place owner (readGPR s (r 10)) 32)
      (target : writeLoan place owner (readGPR s (r 12)) 32)
      (child : Discv5.ShellSockaddr.RISCV64.Linux.Completed s t calls)
      (later : Replay place c owner t trace effects final) :
      Replay place c owner s (calls.map .sockaddr ++ trace) effects final
  | endpoint {s t final trace effects calls}
      (childPlace : Discv5.ShellEndpoint.LinuxRISCV64.Placement)
      (linked : childPlace = endpointPlacement place s)
      (start : pc s = endpointBase (pc owner)) (live : pc s ≠ link owner)
      (returnPC : link s = pc owner + 224)
      (checked : Discv5.ShellEndpoint.LinuxRISCV64.Entry childPlace s)
      (source : readLoan place owner (readGPR s (r 10)) 24)
      (target : writeLoan place owner (readGPR s (r 11)) 32)
      (child : Discv5.ShellEndpoint.LinuxRISCV64.Completed s t calls)
      (later : Replay place c owner t trace effects final) :
      Replay place c owner s (calls.map .endpoint ++ trace) effects final
  | trap {s trapped final trace effects} (i : Site) (actual : currentAt owner s i)
      (op : Operation) (site : i.offset = trapOffset op) (isTrap : i.instr = .ECALL ())
      (grant : trapLoan place owner s op)
      (trap : (prepare 4 (.ECALL ())).run s = .ok (userEnvCall (pc s)) trapped)
      (later : Replay place c owner (resume place s trapped c op) trace effects final) :
      Replay place c owner s (.trap (pc s) (granulesAt (pc s) i.encoding) (arguments place s op) :: trace)
        (observed place s c op :: effects) final

def Finished (place : Placement) (c : Exchange) (s t : Machine)
    (trace : List Observation) (effects : List Receipt) : Prop :=
  Replay place c s s trace effects t ∧ t.regs.get? .PC = some (link s)

end Discv5.ShellOpen.RISCV64.Linux

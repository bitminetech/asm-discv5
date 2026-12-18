import Proofs.Discv5ShellOpenRISCV64LinuxChildLoans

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

open Discv5.ShellReceive.RISCV64.Linux (Outside)
open Discv5.ShellSockaddr.RISCV64.Linux (Encoded Encodes Completed)
open Discv5.ShellSockaddr (sockaddr)

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}

theorem childPatch {t : Machine} {events}
    (e : Entry place ep s) (p : AtSockaddr ep c place s rf state log bound)
    (child : Completed state.machine t events) {a : Address} (b : BitVec 8) (peer : Peer place s a) :
    Replay place c (patch s a b) (patch state.machine a b) (events.map .sockaddr) [] (patch t a b) := by
  have args := childArguments p.reached.address p.reached.regs p.args
  have checked := childEntry e p.reached.frame p.reached.address p.reached.regs p.args
  have replay := RISCV64.Linux.discv5_shell_sockaddr.equal.concurrency _ _ _ _ checked child
    a b (childPeer e args peer) _ _ _ (.done _) child.1 rfl
  have entry := childEntry (e.patched peer b) (p.reached.frame.patched (a := a) (b := b))
    p.reached.address (patchKnown p.reached.regs a b)
    ⟨p.args.sp, p.args.ra, p.args.endpoint, p.args.socketFamily, p.args.output⟩
  have live : pc state.machine ≠ link s :=
    fun eq => childLive e (region := sockaddrCode s) (by simp [executableRegions]) (by change 0 < 144; decide)
      (args.pc.symm.trans eq)
  have source : readLoan place (patch s a b) (readGPR (patch state.machine a b) (r 10)) 32 := by
    rw [readGPRPatch]
    exact sourceLoan (s := s) e p
  have target : writeLoan place (patch s a b) (readGPR (patch state.machine a b) (r 12)) 32 := by
    rw [readGPRPatch]
    exact targetLoan (s := s) e p
  have done : Completed (patch state.machine a b) (patch t a b) events := ⟨replay, child.2⟩
  have step := Replay.sockaddr (owner := patch s a b) (s := patch state.machine a b) (c := c) _ rfl args.pc live args.ra entry source target done (.done _)
  rwa [List.append_nil] at step

def Destination (place : Placement) (s : Machine) (state : RunState) (ep : UDPEndpoint) : Prop :=
  state.registers .a0 = BitVec.ofNat 64 (bindBytes .linux ep).length ∧
    ((List.range (bindBytes .linux ep).length).map fun i =>
      UInt8.ofBitVec ((memoryView place state.machine).byteAt
        ((scratch s).address + BitVec.ofNat 64 i))) = bindBytes .linux ep

theorem childBytes {t : Machine} (args : ChildArguments s ep t)
    (payload : Encodes (sockaddrPlacement place t) t state.machine ep)
    (known : agrees state.machine state.registers) : Destination place s state ep := by
  have fam : UInt64.ofNat (Discv5.ShellSockaddr.RISCV64.Linux.socketFamily t).toNat = family ep := by
    rw [args.family]; exact UInt64.ofNat_toNat
  unfold Encodes at payload
  rw [fam, args.dst] at payload
  let data := sockaddr .linux (family ep) ep
  have small : data.length ≤ 32 := by
    unfold data
    cases ep <;> exact of_decide_eq_true rfl
  have count : (bindBytes .linux ep).length = data.length := by
    unfold bindBytes
    rw [List.length_take, Discv5.ShellSockaddr.sockaddr_length]
    exact Nat.min_eq_left small
  unfold Destination
  rw [count]
  have value : state.machine.regs.get? .x10 = some (state.registers .a0) := known .a0
  refine ⟨Option.some.inj (value.symm.trans payload.1), ?_⟩
  change _ = ((List.range 32).map data.byte).take data.length
  rw [← List.map_take, List.take_range, Nat.min_eq_left small]
  apply List.map_congr_left
  intro i hi
  exact (congrArg UInt8.ofBitVec (payload.2 i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) small))).trans rfl

theorem runChild (e : Entry place ep s) (p : AtSockaddr ep c place s rf state log bound) :
    ∃ after, Cursor ep c place s rf after 57 (initialized ep) log (bound + 33) ∧
      Destination place s after ep ∧ after.registers .s4 = state.registers .s4 := by
  have args := childArguments p.reached.address p.reached.regs p.args
  have checked := childEntry e p.reached.frame p.reached.address p.reached.regs p.args
  obtain ⟨t, events, child, size, _⟩ := RISCV64.Linux.discv5_shell_sockaddr.equal.termination _ _ checked
  have abi := RISCV64.Linux.discv5_shell_sockaddr.equal.abi _ _ _ _ checked child
  have safe := (RISCV64.Linux.discv5_shell_sockaddr.equal.memorySafety _ _ _ _ checked child).2
  have verified := (Discv5.ShellSockaddr.RISCV64.Linux.exact_completed checked child).1
  obtain ⟨regs, known⟩ := childFinalRegisters verified.script checked.fullRegs
  have encoded := childEncoding e p.reached.frame args
  have payload := (RISCV64.Linux.discv5_shell_sockaddr.equal.reference _ _ _ _ checked child).1 ep encoded
  have limited : Outside place (Workspace s) state.machine.mem t.mem := by
    intro a outside
    apply safe
    rintro ⟨v, inside, alias⟩
    rw [args.dst] at inside
    obtain ⟨i, hi, rfl⟩ := region_offset_exists (sockaddrRegion e).1 inside
    exact outside _ (Workspace.offset (s := s) (offset := 64) (width := 32)
      (by decide) (by decide) i hi) alias
  have frame : Kept place s state.machine t := by
    refine ⟨fun r outside => abi.1.registers r (childAmbient outside), ?_,
      abi.1.tags, abi.1.output, abi.1.counter, abi.1.choice⟩
    intro a outside
    exact limited _ (fun b h alias => outside ⟨b, h.writable e, alias⟩)
  let after : RunState :=
    ⟨t, resumedRegisters state.registers regs, state.trace ++ events.map .sockaddr, state.effects⟩
  have live : sockaddrBase (pc s) ≠ link s :=
    childLive e (region := sockaddrCode s) (by simp [executableRegions]) (by change 0 < 144; decide)
  have edge := Replay.sockaddr (c := c) _ rfl args.pc (fun eq => live (args.pc.symm.trans eq))
    args.ra checked (sourceLoan e p) (targetLoan e p) child (.done _)
  have shape : SocketShape (layout ep s) (sockaddrPlacement place state.machine) state.machine := by
    refine ⟨args.pc, args.ra, args.src, args.dst, args.family, ?_⟩
    cases ep <;> exact encoded.2.1
  have reached : Reached ep c place s after (sitePC (pc s) 57) := by
    refine ⟨abi.2.trans (congrArg some args.ra), childPreservedRegisters p.reached.regs known abi.1,
      p.reached.frame.trans frame, ?_, ?_, ?_⟩
    · simpa only [after, List.append_nil] using p.reached.replay.append edge
    · intro a b peer
      simpa only [after, List.append_nil] using (p.reached.peers a b peer).append (childPatch e p child b peer)
    · simpa only [after, List.append_nil] using p.reached.guide.append
        (.sockaddr live checked shape child (.done _))
  refine ⟨after, ⟨reached, p.args.sp, p.source, p.ctx, p.event,
    saved_unchanged e p.saved limited, tail_unchanged e p.tail limited,
    output_unchanged e p.output limited, p.receipts, ?_⟩, childBytes args payload reached.regs, rfl⟩
  simp only [after, List.length_append, List.length_map]
  exact Nat.add_le_add p.budget size

end Discv5.ShellOpen.RISCV64.Linux

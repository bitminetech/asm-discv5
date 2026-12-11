import Proofs.Discv5ShellReceiveRISCV64LinuxPeer
import Proofs.Discv5ShellReceiveRISCV64LinuxTrapSemantics

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc userEnvCall)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

private theorem patchBytes {place : Placement} {owner s : Machine} {a address : Address}
    {b : BitVec 8} {n : Nat} (peer : Peer place owner a) (grant : readLoan place owner address n) :
    mappedBytes (memoryView place (patch s a b)) address n = mappedBytes (memoryView place s) address n := by
  apply Discv5.ShellSend.RISCV64.Linux.bytesViewSame
  intro i inside
  exact congrArg (fun v => v.getD 0) (patchMemory (peerReadAway peer (grant i inside).1))

theorem patchPollCall {place : Placement} {owner s : Machine} {a : Address} {b : BitVec 8}
    (peer : Peer place owner a) (grant : pollLoan place owner (pollCall place s)) :
    pollCall place (patch s a b) = pollCall place s := by
  let fd := readGPR s (r 10)
  let timer := readGPR s (r 12)
  have fdRead : readLoan place owner fd 4 := fun i hi => grant.1 i (by omega)
  have eventsRead : readLoan place owner (fd + 4) 2 := by
    intro i hi
    dsimp only
    have offset : fd + (4 : Address) + BitVec.ofNat 64 i = fd + BitVec.ofNat 64 (4 + i) := address_offset fd 4 i
    rw [offset]
    exact grant.1 (4 + i) (by omega)
  simp only [pollCall, readGPRPatch]
  rw [patchBytes peer fdRead, patchBytes peer eventsRead]
  by_cases absent : timer = 0
  · simp only [show readGPR s (r 12) = 0 from absent, if_true]
    rfl
  rw [if_neg absent, if_neg absent]
  have timeoutRead : readLoan place owner timer 16 := (grant.2.2 absent).1
  have secsRead : readLoan place owner timer 8 := fun i hi => timeoutRead i (by omega)
  have nanosRead : readLoan place owner (timer + 8) 8 := by
    intro i hi
    dsimp only
    have offset : timer + (8 : Address) + BitVec.ofNat 64 i = timer + BitVec.ofNat 64 (8 + i) := address_offset timer 8 i
    rw [offset]
    exact timeoutRead (8 + i) (by omega)
  rw [patchBytes peer secsRead, patchBytes peer nanosRead]

theorem patchReceiveCall {place : Placement} {owner s : Machine} {a : Address} {b : BitVec 8}
    (peer : Peer place owner a) (grant : receiveLoan place owner (receiveCall place s)) :
    receiveCall place (patch s a b) = receiveCall place s := by
  simp only [receiveCall, readGPRPatch]
  rw [patchBytes peer (show readLoan place owner (readGPR s (r 15)) 4 from grant.2.2.1)]

private theorem wordPeer (place : Placement) (m : RAM) (a address : Address) (b : BitVec 8) (n : Nat)
    (word : BitVec (8 * n)) (away : ∀ i < n, place.backing (address + BitVec.ofNat 64 i) ≠ a) :
    storeWord place (m.insert a.toNat b) address n word =
      (storeWord place m address n word).insert a.toNat b :=
  foldPeer (List.range n) (fun i => place.backing (address + BitVec.ofNat 64 i))
    (fun i => word.extractLsb' (8 * i) 8) a b (fun i mem => away i (List.mem_range.mp mem)) m

private theorem partialPeer (place : Placement) (m : RAM) (a address : Address) (b : BitVec 8)
    {n : Nat} (words : List (Fin n × UInt8))
    (away : ∀ i < n, place.backing (address + BitVec.ofNat 64 i) ≠ a) :
    storePartial place (m.insert a.toNat b) address words =
      (storePartial place m address words).insert a.toNat b :=
  foldPeer words (fun item => place.backing (address + BitVec.ofNat 64 item.1.val))
    (fun item => item.2.toBitVec) a b (fun i _ => away i.1.val i.1.isLt) m

theorem pollMemoryPeer {place : Placement} {owner s : Machine} {a : Address} {b : BitVec 8}
    (peer : Peer place owner a) (grant : pollLoan place owner (pollCall place s)) (c : PollCompletion) :
    pollMemory place (patch s a b) c = (pollMemory place s c).insert a.toNat b := by
  let call := pollCall place s
  let m := s.mem
  let mem := c.revents.elim m (fun bits => storeWord place m (call.fds + 6) 2 bits)
  let patched := c.revents.elim (m.insert a.toNat b) (fun bits =>
      storeWord place (m.insert a.toNat b) (call.fds + 6) 2 bits)
  have away : ∀ address, PollWrites call address → place.backing address ≠ a := by
    intro address allowed alias
    exact peer.2.1 ⟨address, allowed.allowed grant, alias⟩
  have revents : patched = mem.insert a.toNat b := by
    unfold patched mem
    cases c.revents with
    | none => rfl
    | some bits =>
      exact wordPeer place m a (call.fds + 6) b 2 bits (fun i hi => away _ (.inl ⟨i, hi, rfl⟩))
  have unfoldLeft : pollMemory place (patch s a b) c =
      (if call.timeout = 0 then patched else
        c.residual.elim patched (fun (sec, ns) =>
          storeWord place (storeWord place patched call.timeout 8 sec) (call.timeout + 8) 8 ns)) := by
    simp only [pollMemory, readGPRPatch]
    rfl
  rw [unfoldLeft, revents]
  change _ = (if call.timeout = 0 then mem else
    c.residual.elim mem (fun (sec, ns) =>
      storeWord place (storeWord place mem call.timeout 8 sec) (call.timeout + 8) 8 ns)).insert a.toNat b
  by_cases expired : call.timeout = 0
  · simp only [expired, if_true]
  simp only [expired, if_false]
  cases c.residual with
  | none => rfl
  | some pair =>
    obtain ⟨sec, ns⟩ := pair
    dsimp only [Option.elim]
    rw [wordPeer place mem a call.timeout b 8 sec (fun i hi => away _ (.inr ⟨expired, i, by omega, rfl⟩))]
    exact wordPeer place (storeWord place mem call.timeout 8 sec) a (call.timeout + 8) b 8 ns
      (fun i hi => away _ (.inr ⟨expired, 8 + i, by omega, address_offset call.timeout 8 i⟩))

theorem receiveMemoryPeer {place : Placement} {owner s : Machine} {a : Address} {b : BitVec 8}
    (peer : Peer place owner a) (grant : receiveLoan place owner (receiveCall place s)) (c : ReceiveCompletion) :
    receiveMemory place (patch s a b) c = (receiveMemory place s c).insert a.toNat b := by
  let call := receiveCall place s
  let payload := fun m => match c.reply with
    | .transferred dg => ((dg.bytes.take packetCapacity).zipIdx).foldl (fun buf (item : UInt8 × Nat) =>
        storeByte place buf (call.buffer + BitVec.ofNat 64 item.2) item.1.toBitVec) m
    | .oversized _ => m
    | .failed _ bytes => storePartial place m call.buffer bytes
  have away : ∀ address, ReceiveWrites call address → place.backing address ≠ a := by
    intro address allowed alias
    exact peer.2.1 ⟨address, allowed.allowed grant, alias⟩
  have payloadPatch : payload (s.mem.insert a.toNat b) = (payload s.mem).insert a.toNat b := by
    unfold payload
    cases c.reply with
    | oversized _ => rfl
    | failed _ bytes =>
      exact partialPeer place s.mem a call.buffer b bytes (fun i hi => away _ (.inl ⟨i, hi, rfl⟩))
    | transferred dg =>
      apply foldPeer
      intro item member
      obtain ⟨byte, i⟩ := item
      rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at member
      have fits := member.1
      simp only [List.length_take] at fits
      exact away _ (.inl ⟨i, by omega, rfl⟩)
  have left : receiveMemory place (patch s a b) c =
      c.senderLength.elim (storePartial place (payload (s.mem.insert a.toNat b)) call.sender c.senderBytes)
        (fun n => storeWord place (storePartial place (payload (s.mem.insert a.toNat b))
          call.sender c.senderBytes) call.lengthWord 4 n) := by
    simp only [receiveMemory, readGPRPatch]
    rfl
  rw [left, payloadPatch, partialPeer place (payload s.mem) a call.sender b c.senderBytes
    (fun i hi => away _ (.inr (.inl ⟨i, hi, rfl⟩)))]
  let bytes := storePartial place (payload s.mem) call.sender c.senderBytes
  change _ = (c.senderLength.elim bytes (fun n => storeWord place bytes call.lengthWord 4 n)).insert a.toNat b
  cases c.senderLength with
  | none => rfl
  | some n =>
    exact wordPeer place bytes a call.lengthWord b 4 n
      (fun i hi => away _ (.inr (.inr ⟨i, hi, rfl⟩)))

theorem patchPoll {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine} {a : Address} {b : BitVec 8}
    (entry : Entry place table socket deadline owner) (kept : Kept place owner owner s)
    (address : s.regs.get? .PC = some (sitePC (pc owner) 35))
    (grant : pollLoan place owner (pollCall place s))
    (number : (pollCall place s).number = 73)
    (c : PollCompletion) (peer : Peer place owner a) :
    Replay place (patch owner a b) (patch s a b)
      [.poll (pc s) (granulesAt (pc s) (siteAt 35).encoding) (pollCall place s)]
      [.poll (pollCall place s) c]
      (patch (complete (put s .nextPC (pc s + 4)) (pc s + 4) (rawPoll c)
        (pollMemory place s c)) a b) := by
  have checked := entry.patched peer b
  have frame := Kept.patched (a := a) (b := b) kept
  have stable := frame.runtime checked
  have actual := currentAt_of_entry checked ⟨stable, frame.memory⟩ (slotListed 35) address
  have prepared := trapPrepare (stable.1.trans checked.user) address
  have call : pollCall place (patch s a b) = pollCall place s := patchPollCall peer grant
  have granted : pollLoan place (patch owner a b) (pollCall place (patch s a b)) := by
    rw [call]
    exact grant
  have number' : (pollCall place (patch s a b)).number = 73 := call.symm ▸ number
  have step := Replay.poll (siteAt 35) actual rfl rfl granted number' prepared c (.done _)
  have resume : pc (patch s a b) + 4 = pc s + 4 := rfl
  have finish :
      complete (put (patch s a b) .nextPC (pc (patch s a b) + 4)) (pc (patch s a b) + 4)
        (rawPoll c) (pollMemory place (patch s a b) c) =
      patch (complete (put s .nextPC (pc s + 4)) (pc s + 4) (rawPoll c) (pollMemory place s c)) a b := by
    rw [resume, patchPut, pollMemoryPeer peer grant]
    rfl
  rw [call, finish] at step
  exact step

theorem patchReceive {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine} {a : Address} {b : BitVec 8}
    (entry : Entry place table socket deadline owner) (kept : Kept place owner owner s)
    (address : s.regs.get? .PC = some (sitePC (pc owner) 57))
    (grant : receiveLoan place owner (receiveCall place s))
    (number : (receiveCall place s).number = 207) (flags : (receiveCall place s).flags = 64)
    (c : ReceiveCompletion) (peer : Peer place owner a) :
    Replay place (patch owner a b) (patch s a b)
      [.receive (pc s) (granulesAt (pc s) (siteAt 57).encoding) (receiveCall place s)]
      [.receive (receiveCall place s) c]
      (patch (complete (put s .nextPC (pc s + 4)) (pc s + 4) (rawReceive c)
        (receiveMemory place s c)) a b) := by
  have checked := entry.patched peer b
  have frame := Kept.patched (a := a) (b := b) kept
  have stable := frame.runtime checked
  have actual := currentAt_of_entry checked ⟨stable, frame.memory⟩ (slotListed 57) address
  have prepared := trapPrepare (stable.1.trans checked.user) address
  have call : receiveCall place (patch s a b) = receiveCall place s := patchReceiveCall peer grant
  have granted : receiveLoan place (patch owner a b) (receiveCall place (patch s a b)) := by
    rw [call]
    exact grant
  have number' : (receiveCall place (patch s a b)).number = 207 := call.symm ▸ number
  have tagged : (receiveCall place (patch s a b)).flags = 64 := call.symm ▸ flags
  have step := Replay.receive (siteAt 57) actual rfl rfl granted number' tagged prepared c (.done _)
  have resume : pc (patch s a b) + 4 = pc s + 4 := rfl
  have finish :
      complete (put (patch s a b) .nextPC (pc (patch s a b) + 4)) (pc (patch s a b) + 4)
        (rawReceive c) (receiveMemory place (patch s a b) c) =
      patch (complete (put s .nextPC (pc s + 4)) (pc s + 4) (rawReceive c) (receiveMemory place s c)) a b := by
    rw [resume, patchPut, receiveMemoryPeer peer grant]
    rfl
  rw [call, finish] at step
  exact step

end Discv5.ShellReceive.RISCV64.Linux

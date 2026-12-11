import Proofs.Discv5ShellReceiveRISCV64LinuxPublicBase
import Proofs.Discv5ShellReceiveRISCV64LinuxTrapSemantics

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc userEnvCall)

set_option maxHeartbeats 1800000


private theorem publicBytes {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine} {live : RAM} {address : Address} {n : Nat}
    (entry : Entry place table socket deadline owner)
    (same : SameRAM (EventBacking place owner) s.mem live) (grant : readLoan place owner address n) :
    mappedBytes (memoryView place {s with mem := live}) address n = mappedBytes (memoryView place s) address n :=
  ((show PublicView _ s {s with mem := live} from ⟨rfl, same⟩).bytes address n
    (fun i hi => readVisible entry (grant i hi).1)).symm

theorem publicPollCall {place : Placement} {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    {owner s : Machine} {live : RAM}
    (entry : Entry place table socket deadline owner)
    (same : SameRAM (EventBacking place owner) s.mem live) (grant : pollLoan place owner (pollCall place s)) :
    pollCall place {s with mem := live} = pollCall place s := by
  let fd := readGPR s (r 10)
  let timer := readGPR s (r 12)
  have fdRead : readLoan place owner fd 4 := fun i hi => grant.1 i (by omega)
  have eventsRead : readLoan place owner (fd + 4) 2 := by
    intro i hi
    dsimp only
    have offset : fd + (4 : Address) + BitVec.ofNat 64 i = fd + BitVec.ofNat 64 (4 + i) := address_offset fd 4 i
    rw [offset]
    exact grant.1 (4 + i) (by omega)
  simp only [pollCall, readGPR_setMemory]
  rw [publicBytes entry same fdRead, publicBytes entry same eventsRead]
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
  rw [publicBytes entry same secsRead, publicBytes entry same nanosRead]

theorem publicReceiveCall {place : Placement} {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    {owner s : Machine} {live : RAM}
    (entry : Entry place table socket deadline owner)
    (same : SameRAM (EventBacking place owner) s.mem live) (grant : receiveLoan place owner (receiveCall place s)) :
    receiveCall place {s with mem := live} = receiveCall place s := by
  simp only [receiveCall, readGPR_setMemory]
  rw [publicBytes entry same (show readLoan place owner (readGPR s (r 15)) 4 from grant.2.2.1)]


private theorem publicWord {hidden : Address → Prop} (place : Placement)
    {m n : RAM} (same : SameRAM hidden m n) (address : Address) (width : Nat) (v : BitVec (8 * width)) :
    SameRAM hidden (storeWord place m address width v) (storeWord place n address width v) :=
  same.fold (List.range width) (fun i => place.backing (address + BitVec.ofNat 64 i))
    (fun i => v.extractLsb' (8 * i) 8)

private theorem pollMemoryPublic {place : Placement} {owner s : Machine} {live : RAM}
    (same : SameRAM (EventBacking place owner) s.mem live) (c : PollCompletion) :
    SameRAM (EventBacking place owner) (pollMemory place s c) (pollMemory place {s with mem := live} c) := by
  let fd := readGPR s (r 10)
  let timer := readGPR s (r 12)
  let revents := fun m => c.revents.elim m (fun bits => storeWord place m (fd + 6) 2 bits)
  have prior : SameRAM (EventBacking place owner) (revents s.mem) (revents live) := by
    unfold revents
    cases c.revents with
    | none => exact same
    | some bits => exact publicWord place same (fd + 6) 2 bits
  simp only [pollMemory, readGPR_setMemory]
  change SameRAM _ (if timer = 0 then revents s.mem else _) (if timer = 0 then revents live else _)
  by_cases unarmed : timer = 0
  · simpa only [unarmed, if_true] using prior
  · simp only [unarmed, if_false]
    cases h : c.residual with
    | none => simp only [Option.elim]; exact prior
    | some pair =>
      obtain ⟨sec, nanos⟩ := pair
      simp only [Option.elim]
      exact publicWord place (publicWord place prior timer 8 sec) (timer + 8) 8 nanos

private def writePayload (place : Placement) (buffer : Address) (c : ReceiveCompletion) (m : RAM) : RAM :=
  match c.reply with
  | .transferred dg => ((dg.bytes.take packetCapacity).zipIdx).foldl (fun buf (item : UInt8 × Nat) =>
      storeByte place buf (buffer + BitVec.ofNat 64 item.2) item.1.toBitVec) m
  | .oversized _ => m
  | .failed _ bytes => storePartial place m buffer bytes

private theorem payloadHidden {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine} (entry : Entry place table socket deadline owner)
    (grant : receiveLoan place owner (receiveCall place s)) (m : RAM) (c : ReceiveCompletion) :
    SameRAM (EventBacking place owner) (writePayload place (readGPR s (r 11)) c m) m := by
  have allowed (i : Nat) (hi : i < packetCapacity) :
      EventBacking place owner (place.backing (readGPR s (r 11) + BitVec.ofNat 64 i)) := by
    refine ⟨_, ?_, rfl⟩
    have buffer : readGPR s (r 11) = (eventStorage owner).base + 56 := grant.2.2.2.2
    rw [buffer]
    exact region_span (entry.valid (eventStorage owner) (by simp [writableRegions]))
      (offset := 56) (width := packetCapacity) (by change 56 + packetCapacity ≤ eventCapacity; decide) i hi
  unfold writePayload
  cases c.reply with
  | oversized _ => exact .refl _ _
  | failed _ bytes =>
    exact SameRAM.hideFold bytes (fun item => place.backing (readGPR s (r 11) + BitVec.ofNat 64 item.1.val))
      (fun item => item.2.toBitVec) m (fun item _ => allowed item.1.val item.1.isLt)
  | transferred dg =>
    apply SameRAM.hideFold
    intro item member
    obtain ⟨byte, i⟩ := item
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at member
    have fits := member.1
    simp only [List.length_take] at fits
    exact allowed i (by omega)

private theorem receiveMemoryPublic {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine} {live : RAM} {c d : ReceiveCompletion}
    (entry : Entry place table socket deadline owner)
    (grant : receiveLoan place owner (receiveCall place s))
    (same : SameRAM (EventBacking place owner) s.mem live) (response : ReceivePublic c d) :
    SameRAM (EventBacking place owner) (receiveMemory place s c) (receiveMemory place {s with mem := live} d) := by
  have payload := (payloadHidden entry grant s.mem c).trans (same.trans (payloadHidden entry grant live d).symm)
  let sender := fun (m : RAM) => storePartial place m (readGPR s (r 14)) c.senderBytes
  have sent : SameRAM (EventBacking place owner)
      (sender (writePayload place (readGPR s (r 11)) c s.mem))
      (sender (writePayload place (readGPR s (r 11)) d live)) :=
    payload.fold c.senderBytes (fun item => place.backing (readGPR s (r 14) + BitVec.ofNat 64 item.1.val))
      (fun item => item.2.toBitVec)
  simp only [receiveMemory, readGPR_setMemory, ← response.sender, ← response.length]
  change SameRAM _ (c.senderLength.elim (sender _) _) (c.senderLength.elim (sender _) _)
  cases c.senderLength with
  | none => exact sent
  | some n => exact publicWord place sent (readGPR s (r 15)) 4 n

theorem pollPublic {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine}
    (entry : Entry place table socket deadline owner) (kept : Kept place owner owner s)
    (address : s.regs.get? .PC = some (sitePC (pc owner) 35))
    (grant : pollLoan place owner (pollCall place s))
    (number : (pollCall place s).number = 73) (c : PollCompletion) :
    PublicEdge place owner s (complete (put s .nextPC (pc s + 4)) (pc s + 4) (rawPoll c)
        (pollMemory place s c))
      [.poll (pc s) (granulesAt (pc s) (siteAt 35).encoding) (pollCall place s)]
      [.poll (pollCall place s) c] := by
  intro ram live other original current transcript
  cases transcript with
  | poll _ rest =>
    cases rest
    have checked := entry.onPublicRAM ram original
    have frame := PublicView.frame kept ram live original current
    have stable := frame.runtime checked
    have actual := currentAt_of_entry checked ⟨stable, frame.memory⟩ (slotListed 35) address
    have prepared := trapPrepare (stable.1.trans checked.user) address
    have call := publicPollCall entry current grant
    have granted : pollLoan place {owner with mem := ram} (pollCall place {s with mem := live}) :=
      call.symm ▸ grant
    have number' : (pollCall place {s with mem := live}).number = 73 := call.symm ▸ number
    have step := Replay.poll (siteAt 35) actual rfl rfl granted number' prepared c (.done _)
    rw [call] at step
    refine ⟨_, _, step, rfl, ?_⟩
    refine ⟨?_, pollMemoryPublic current c⟩
    have result : rawPoll c = rawPoll c := rfl
    rw [result]
    rfl

theorem receivePublic {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine}
    (entry : Entry place table socket deadline owner) (kept : Kept place owner owner s)
    (address : s.regs.get? .PC = some (sitePC (pc owner) 57))
    (grant : receiveLoan place owner (receiveCall place s))
    (number : (receiveCall place s).number = 207) (flags : (receiveCall place s).flags = 64) (c : ReceiveCompletion) :
    PublicEdge place owner s (complete (put s .nextPC (pc s + 4)) (pc s + 4) (rawReceive c)
        (receiveMemory place s c))
      [.receive (pc s) (granulesAt (pc s) (siteAt 57).encoding) (receiveCall place s)]
      [.receive (receiveCall place s) c] := by
  intro ram live other original current transcript
  cases transcript with
  | @receive xs ys _ d response rest =>
    cases rest
    have checked := entry.onPublicRAM ram original
    have frame := PublicView.frame kept ram live original current
    have stable := frame.runtime checked
    have actual := currentAt_of_entry checked ⟨stable, frame.memory⟩ (slotListed 57) address
    have prepared := trapPrepare (stable.1.trans checked.user) address
    have call := publicReceiveCall entry current grant
    have granted : receiveLoan place {owner with mem := ram} (receiveCall place {s with mem := live}) :=
      call.symm ▸ grant
    have number' : (receiveCall place {s with mem := live}).number = 207 := call.symm ▸ number
    have tagged : (receiveCall place {s with mem := live}).flags = 64 := call.symm ▸ flags
    have step := Replay.receive (siteAt 57) actual rfl rfl granted number' tagged prepared d (.done _)
    rw [call] at step
    refine ⟨_, _, step, rfl, ?_⟩
    refine ⟨?_, receiveMemoryPublic entry grant current response⟩
    have result : rawReceive c = rawReceive d := response.result
    rw [result]
    rfl

end Discv5.ShellReceive.RISCV64.Linux

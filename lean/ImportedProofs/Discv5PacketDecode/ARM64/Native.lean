import ImportedProofs.Discv5PacketDecode.ARM64.Setup
import Proofs.ARM64.LinkedExecution
import Proofs.Poly1305.ARM64Replay

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine checkStraightLine_permitted local_running_before
  local_codeLoaded linear_pc)
open Crypto.AES128CTR.ARM64 (CtrRoutine)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def sequential (pc sp : Addr) (touch : List DataAccess := []) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, touch⟩

inductive Routine
  | decode | copy | loadBE | ctr (child : CtrRoutine)

def imageAt (base copy ctr loadBE : Addr) (calls : CallWords) : Routine → Program
  | .decode => program base calls
  | .copy => Discv5.Copy.ARM64.program copy
  | .loadBE => Discv5.LoadBE.ARM64.program loadBE
  | .ctr child => child.program ctr

theorem fetch_at {base : Addr} {calls : CallWords} {s : State} {offset : Nat} {op : Instr}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fit : offset < 2^64)
    (decoded : decodeAt (fun addr => program addr calls) offset = some op) :
    (program base calls).fetch s.pc = some op := by
  have relative : (s.pc - base).toNat = offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have unhooked : (program base calls).externAt? s.pc = none := by
    simp [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
  unfold Program.fetch
  rw [unhooked]
  change ((program base calls).readWordOff (s.pc - base).toNat).bind decode = _
  rw [relative]
  exact decoded

theorem one_step {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {offset : Nat} {op : Instr} (pc : s.pc = base + BitVec.ofNat 64 offset) (fit : offset < 2^64)
    (decoded : decodeAt (fun addr => program addr calls) offset = some op)
    (loaded : (program base calls).CodeLoaded s.mem) (allowed : Operation op)
    (running : s.status = .Running) (live : (execute op s).status = .Running) :
    LinkedExecution (imageAt base copy ctr loadBE calls) s [instructionObservation op s] (execute op s) := by
  have site := fetch_at pc fit decoded
  exact @LinkedExecution.step Routine (imageAt base copy ctr loadBE calls) s _ op .decode []
    allowed running site (loaded_fetch_of_fetch loaded site) (.nil _ live)

private theorem earlier_live (code : List Instr) (s : State)
    (allowed : code.all Crypto.Poly1305.ARM64.localInstruction = true)
    (live : (runDecoded code s).status = .Running) : s.status = .Running := by
  induction code generalizing s with
  | nil => exact live
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact local_running_before op allowed.1 s (ih (execute op s) allowed.2 live)

theorem fragment {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {offset : Nat} {code : List Instr}
    (checked : checkStraightLine (fun addr => program addr calls) offset code = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (loaded : (program base calls).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) :
    LinkedExecution (imageAt base copy ctr loadBE calls) s (decodedEvents code s) (runDecoded code s) := by
  induction code generalizing s offset with
  | nil => exact .nil s done
  | cons op tail ih =>
    simp only [checkStraightLine, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fit⟩, permitted⟩, linear⟩, rest⟩ := checked
    let next := execute op s
    have live := earlier_live tail next (checkStraightLine_permitted rest) done
    have site := fetch_at pc fit decoded
    have before := local_running_before op permitted s live
    cases tail with
    | nil =>
      exact @LinkedExecution.step Routine (imageAt base copy ctr loadBE calls) s next op .decode []
        (.localStep permitted) before site (loaded_fetch_of_fetch loaded site) (.nil next live)
    | cons first tail =>
      have moved := linear_pc op (by simpa using linear) s live
      change next.pc = _ at moved
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      have later := ih rest moved (local_codeLoaded op permitted s loaded) done
      exact @LinkedExecution.step Routine (imageAt base copy ctr loadBE calls) s _ op .decode
        (decodedEvents (first :: tail) next) (.localStep permitted) before site (loaded_fetch_of_fetch loaded site) later

theorem setup_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 0 setupOps = true := rfl

theorem Entry.setup_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId) :
    LinkedExecution (imageAt base copy ctr loadBE calls) s (decodedEvents setupOps s)
      (atSize s (BitVec.ofNat 64 packet.bytes.size)) := by
  have live : (runDecoded setupOps s).status = .Running := by
    rw [entry.setup]
    exact entry.live
  have pc : s.pc = base + BitVec.ofNat 64 0 := by simpa using entry.pc
  have executed := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE)
    (setup_checked calls) pc entry.wrapperImage live
  rwa [entry.setup] at executed

theorem fetch_address_in_code {image : Program} {pc : Addr} {op : Instr}
    (found : image.fetch pc = some op) :
    Discv5.Copy.ARM64.Within image.base image.code.length pc := by
  have bound : (pc - image.base).toNat < image.code.length := by
    unfold Program.fetch at found
    split at found
    · contradiction
    obtain ⟨word, read, _⟩ := Option.bind_eq_some_iff.mp found
    unfold Program.readWordOff at read
    split at read
    · contradiction
    split at read
    · rename_i b₀ b₁ b₂ b₃ tail row
      have h := congrArg List.length row
      simp only [List.length_drop, List.length_cons] at h
      omega
    · contradiction
  exact ⟨(pc - image.base).toNat, bound, (address_reconstruct image.base pc).symm⟩

end Discv5.PacketDecode.ARM64

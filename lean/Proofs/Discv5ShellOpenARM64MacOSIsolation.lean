import Proofs.Discv5ShellOpenARM64MacOSReturn
import Proofs.Discv5ShellReceiveARM64LinuxAmbient

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ENREndpoint.ARM64 (read64_same read32_same allPerm_same)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable [host : Host] {ep : UDPEndpoint} {owner s t u : State} {c : Environment} {op : Operation}

open Discv5.ShellReceive.ARM64.Linux (supportedKind)
open Discv5.Bucket.ARM64 (write64_outside)

def classified : Instr → Bool
  | .str .W32 .. | .str .X64 .. | .stp .W64 .. => true
  | .str .. | .stp .. => false
  | i => supportedKind i

omit host in
theorem wrapper_classified : ∀ i : Slot, ((decoded i).map classified).getD false = true := by
  decide +kernel

omit host in
theorem no_store {base : Address} {i : Instr} (s : State)
    (kind : supportedKind i = true)
    (no : (match i with | .stp .. | .str .. => false | _ => true) = true) :
    ((userProgram base).evalInst i s).mem = s.mem := by
  cases i <;> simp only [supportedKind] at kind <;> try contradiction
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    execLdr, execLdp]
  all_goals repeat' split <;> simp_all [State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, State.setPState, State.setStatus]
  all_goals rfl

theorem caller_away (e : Entry ep owner) (k : Operation) {a : Address} {n : Nat}
    (writes : InLoan (callerWrites owner) a n) {i : Nat} (hi : i < 8) :
    ¬ Discv5.ShellSockaddr.ARM64.Within a n (pointer owner.pc k + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, eq⟩
  obtain ⟨r, mem, hit⟩ := writes j hj
  rw [← eq] at hit
  exact e.systemApart _ (pointer_write owner k) r mem _ (pointer_inside e k hi) hit

omit host in
theorem store_pair_outside (m : Memory) (p x y a : Address)
    (away : ¬ Discv5.ShellSockaddr.ARM64.Within p 16 a) :
    ((m.write64 p x).write64 (p+8) y).cells a = m.cells a := by
  rw [write64_outside, write64_outside]
  · rintro ⟨i,hi,rfl⟩
    exact away ⟨i, by omega,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact away ⟨8+i, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl⟩

omit host in
theorem store_word_outside (m : Memory) (p a : Address) (x : BitVec 32)
    (away : ¬ Discv5.ShellSockaddr.ARM64.Within p 4 a) :
    (m.write32 p x).cells a = m.cells a := by
  rw [Discv5.ENREndpoint.ARM64.write32_bytes]
  exact Discv5.Copy.ARM64.writeBytes_outside _ _ _ _ away

end Discv5.ShellOpen.ARM64.MacOS

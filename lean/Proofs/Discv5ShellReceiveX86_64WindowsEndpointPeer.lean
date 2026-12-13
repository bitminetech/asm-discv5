import Proofs.Discv5ShellReceiveX86_64WindowsClockPeer
import Proofs.Discv5ShellReceiveX86_64LinuxChildPeer

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (patch_outside)
open Discv5.ShellReceive.X86_64.Linux (ReadOutside WriteOutside patch_endpoint_instruction)
open Discv5.ShellEndpoint.X86_64
  (Completed Segment ImageLoaded memoryImage EventGranted inputRegion outputRegion returnSlot continuation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem region_of_offsets {a p : Val} {n : Nat}
    (away : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) : ¬(⟨p,n⟩ : Region).Contains a := by
  intro inside
  change p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + n at inside
  apply away (a-p).toNat
  · rw [BitVec.toNat_sub_of_le inside.1]
    have := inside.2
    change a.toNat < p.toNat + n at this
    omega
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem endpoint_image_peer {a base : Val} {s : Cpu} (byte : BitVec 8)
    (outside : ∀ i < (Discv5.ShellEndpoint.X86_64.image .windows).length,
      a ≠ base + BitVec.ofNat 64 i) :
    memoryImage .windows base (patch s a byte).mem = memoryImage .windows base s.mem := by
  unfold memoryImage
  apply List.map_congr_left
  intro i mem
  exact congrArg UInt8.ofBitVec (patch_outside _ _ _ _ (outside i (List.mem_range.mp mem)).symm)

private theorem endpoint_run_peer {g start s t base a stop trace}
    (byte : BitVec 8)
    (code : ∀ i < (Discv5.ShellEndpoint.X86_64.image .windows).length,
      a ≠ base + BitVec.ofNat 64 i)
    (source : ¬(inputRegion start).Contains a) (output : ¬(outputRegion start).Contains a)
    (ret : ¬(returnSlot start).Contains a)
    (run : Completed .windows base stop s trace t)
    (grants : ∀ e ∈ trace, EventGranted .windows g start e) :
    Completed .windows base stop (patch s a byte) trace (patch t a byte) := by
  induction run with
  | returned atReturn => exact .returned atReturn
  | @next s final instr tail live away fetched suffix ih =>
    have front := grants (Discv5.ShellEndpoint.X86_64.observe s instr) (by simp)
    have rd : ReadOutside a (Discv5.ShellEndpoint.X86_64.observe s instr) := by
      intro p size reads i fit equal
      rcases (front.2.1 p size reads i fit).1 with src | link
      · exact source (equal ▸ src)
      · exact ret (equal ▸ link)
    have wr : WriteOutside a (Discv5.ShellEndpoint.X86_64.observe s instr) := by
      intro p size writes i fit equal
      exact output (equal ▸ (front.2.2 p size writes i fit).1)
    have found : Discv5.ShellEndpoint.X86_64.fetch .windows base (patch s a byte) = some instr := by
      unfold Discv5.ShellEndpoint.X86_64.fetch
      rw [endpoint_image_peer byte code]
      exact fetched
    have next := ih (fun e mem => grants e (List.mem_cons_of_mem _ mem))
    unfold Discv5.ShellEndpoint.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obs, effect⟩ := patch_endpoint_instruction s instr a byte _ fetched live rd wr
      change step instr (patch s a byte) = patch (step instr s) a byte at effect
      change Discv5.ShellEndpoint.X86_64.observe (patch s a byte) instr = _ at obs
      have run := Completed.next (s := patch s a byte) live away found (effect.symm ▸ next)
      rwa [obs] at run
    · cases fetched

theorem endpoint_child_peer {g api table socket deadline owner a trace t} {s : Cpu}
    (entry : Entry g api table socket deadline owner) (peer : Peer api owner a)
    (pc : s.rip = endpointPC owner.rip) (sp : s.regs.rsp = localBase owner - 8)
    (native : Discv5.ShellEndpoint.X86_64.Entry .windows ⟨g.executable, g.readable, g.writable⟩ s)
    (source : Reads g owner s.regs.rdi 24) (output : Writes g owner s.regs.rsi 32)
    (run : Completed .windows s.rip (resume s) s trace t) (byte : BitVec 8) :
    Discv5.ShellEndpoint.X86_64.Entry .windows ⟨g.executable, g.readable, g.writable⟩ (patch s a byte) ∧
      Completed .windows s.rip (resume (patch s a byte)) (patch s a byte) trace (patch t a byte) := by
  let code := Discv5.ShellEndpoint.X86_64.code .windows s
  have codeMem : code ∈ linkedCode owner := by simp [code, Discv5.ShellEndpoint.X86_64.code, pc, linkedCode]
  have codeApart := peer_region peer (r := code) (by simp [codeMem]) native.codeValid
  have ret := child_return_peer entry peer sp byte
  have cont : continuation (patch s a byte) = continuation s := ret
  have loaded : ImageLoaded .windows s.rip (patch s a byte).mem :=
    (endpoint_image_peer byte codeApart).trans native.image
  have grant := ((Discv5.ShellEndpoint.X86_64.prove .windows).memorySafety _ _ _ _ native run).1
  refine ⟨{ native with
    image := loaded
    returnOutside := by simpa only [cont] using native.returnOutside
    returnCanonical := by simpa only [cont] using native.returnCanonical
    returnExec := by simpa only [cont] using native.returnExec }, ?_⟩
  rw [ret]
  exact endpoint_run_peer byte codeApart (region_of_offsets (peer_read peer source))
    (region_of_offsets (peer_write peer output))
    (region_of_offsets (child_return_apart entry peer sp)) run grant

end Discv5.ShellReceive.X86_64.Windows

import ImportedProofs.Discv5PacketDecode.X86_64.VersionData

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open EthLibPacket.Networking.Discv5 (NodeId PROTOCOL_ID)
open EthLibPacket.Cryptography.Aes (Block)

structure VersionChecked (p : Program) (initial out : Cpu) (packet : ByteList)
    (node : NodeId) (iv : Block) : Prop extends ClearPrefix p initial out packet node iv where
  pc : out.rip = if ((clearBytes packet node iv).drop 6).take 2 = [0, 0]
    then p.wrapper + 736#64 else p.wrapper + 254#64

theorem Entry.version_stage {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : ProtocolChecked p initial s packet node iv)
    (passed : (clearBytes packet node iv).take 6 = PROTOCOL_ID) (size : WellSized packet)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ (events : List Event) (out : Cpu), Schedule p.wrapper p.calls a peer tick s events out ∧
      VersionChecked p initial out packet node iv ∧ events = versionEvents p (plaintextBase initial) := by
  have pc : s.rip = p.wrapper + 233#64 := ready.pc.trans (if_pos passed)
  obtain ⟨events, ran, exactEvents⟩ := entry.version_replay pc ready.live ready.source ready.images
  let result := versionGuard s
  have code (i : Nat) (fit : i < extent) :
      (p.scope initial packet.size).protected (p.wrapper + BitVec.ofNat 64 i) :=
    .inl (Program.executable_shared (.inl (Crypto.ARM64.Imported.caller_region_contains_offset
      p.code entry.wrapperPlaced i fit)))
  obtain ⟨newMem, newRun, newHeld⟩ :=
    ran.scheduled peer entry.authorityScope code tick s.mem (fun _ _ => rfl)
  obtain ⟨nextPC, live, memory, sp, source, header, length⟩ :=
    version_guard_state p.wrapper s ready.live pc (entry.code_at (offset := 736) (by decide)).1
  have target : result.rip = if ((clearBytes packet node iv).drop 6).take 2 = [0, 0]
      then p.wrapper + 736#64 else p.wrapper + 254#64 := by
    rw [nextPC]
    have test : (versionLanes s == 0#64) = true ↔ ((clearBytes packet node iv).drop 6).take 2 = [0, 0] :=
      beq_iff_eq.trans (ready.version_policy size)
    by_cases zero : ((clearBytes packet node iv).drop 6).take 2 = [0, 0]
    · rw [if_pos (test.mpr zero), if_pos zero]
    · rw [if_neg (fun yes => zero (test.mp yes)), if_neg zero]
  have stable (x : Val) (held : (p.scope initial packet.size).protected x) :
      newMem.read x = s.mem.read x := by
    have eq := newHeld x held
    rwa [memory] at eq
  have images : Images p {result with mem := newMem} :=
    entry.images_frame ready.images (fun x h => stable x (.inl h))
  exact ⟨events, {result with mem := newMem}, newRun,
    ⟨⟨live, (congrArg (·.2.2.2.2.2) ran.platform).trans ready.direction, sp.trans ready.stack, header.trans ready.header, length.trans ready.length,
      source.trans ready.source, images, fun x h => (stable x (.inl h)).trans (ready.shared x h),
      entry.header_iv_borrowed ready.ivBytes stable, entry.clear_bytes_frame ready.plaintext stable,
      fun x h => (stable x (entry.spill_protected h)).trans (ready.spills x h)⟩, target⟩, exactEvents⟩

end Discv5.PacketDecode.X86_64

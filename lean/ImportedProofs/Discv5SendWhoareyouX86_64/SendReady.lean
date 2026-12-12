import ImportedProofs.Discv5SendWhoareyouX86_64.PacketStage

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def packetGrants (a : Authority) : Discv5.SendPacket.X86_64.Grants :=
  ⟨a.executable, a.readable, a.writable⟩

theorem Entry.send_ready {p : Program} {a : Authority} {actual : Nat} {s child : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (layout : SendLayout s child) (pc : child.rip = p.send)
    (live : child.ms = none) (forward : child.flags.df = false) (images : Images p child)
    (pointer : ∀ x, (regionSlice (scratchRegion s) 16 8).Contains x → child.mem.read x = s.mem.read x)
    (bytes : ∀ x, (SendNative.queueRegion s actual).Contains x → child.mem.read x = s.mem.read x)
    (back : Discv5.SendPacket.X86_64.continuation child = Callee.sendPacket.resume p.base) :
    Discv5.SendPacket.X86_64.Entry (SendPlan.scopedGrants (p.scope s actual) (packetGrants a)) actual child := by
  let scope := p.scope s actual
  let g : Discv5.SendPacket.X86_64.Grants := SendPlan.scopedGrants scope (packetGrants a)
  have codeShared (r) (mem : r ∈ SendNative.codeRegions p.send) (x) (hit : r.Contains x) : scope.shared x :=
    .inr (.inr (.inr (.inr (.inl ⟨r, mem, hit⟩))))
  have slotShared (x) (hit : (challengeRegion s).Contains x) : scope.shared x :=
    .inr (.inr (.inr (.inr (.inr (.inl hit)))))
  have stackOwn (x) (hit : (privateStack s).Contains x) : scope.exclusive x := .inl hit
  have scratchOwn (x) (hit : (scratchRegion s).Contains x) : scope.exclusive x := .inr (.inl hit)
  have queueOwn (x) (hit : (SendNative.queueRegion s actual).Contains x) : scope.exclusive x :=
    .inr (.inr hit)
  have policy : SendNative.Grants s p.send actual g := by
    refine ⟨entry.sendCode, entry.sendBelow, ?_, ?_, ?_, ?_, ?_⟩
    · intro r member x hit
      have shared := codeShared r member x hit
      exact ⟨⟨entry.packetExecutable r member x hit, .inl shared⟩, entry.code x shared⟩
    · intro x hit
      have own := stackOwn x hit
      have read := entry.readable x (.inr own)
      exact ⟨⟨read.2, .inr own⟩, ⟨(entry.writable x own).2, own⟩, read.1⟩
    · intro x hit
      have shared := slotShared x hit
      exact ⟨⟨(entry.readable x (.inl shared)).2, .inl shared⟩, entry.code x shared⟩
    · intro x hit
      have own := scratchOwn x hit
      have read := entry.readable x (.inr own)
      exact ⟨⟨read.2, .inr own⟩, read.1⟩
    · intro x hit
      have own := queueOwn x hit
      have read := entry.readable x (.inr own)
      exact ⟨⟨read.2, .inr own⟩, ⟨(entry.writable x own).2, own⟩, read.1⟩
  have geometry : SendNative.Geometry s p.send actual := by
    refine ⟨fun x hit => entry.stackQueue x hit.symm, fun x hit => entry.stackSlot x hit.symm,
      fun x hit => entry.stackScratch x hit.symm, ?_, ?_, fun x hit => entry.scratchQueue x hit.symm, ?_⟩
    · intro r member x code stk
      exact entry.noAlias x (codeShared r member x code) (stackOwn x stk)
    · intro x hit
      exact entry.noAlias x (slotShared x hit.2) (queueOwn x hit.1)
    · intro r member x code queue
      exact entry.noAlias x (codeShared r member x code) (queueOwn x queue)
  obtain ⟨queue, eq⟩ := SendNative.queue_region layout entry.queue
    (regionSlice_valid _ _ _ entry.scratch (by change 24 ≤ 65536; decide)) pointer bytes
  have retCode := entry.callsite_bytes .sendPacket
  have retShared : scope.shared (Callee.sendPacket.resume p.base) := .inl retCode
  have sp : child.regs.rsp + 8#64 = (privateStack s).base + 1432#64 := by
    rw [layout.stack]
    simp [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  apply SendNative.entry layout pc live forward images.packet entry.challenge.valid entry.scratch entry.stack
    queue eq policy geometry
  · rw [sp]
    have inside := caller_region_contains_offset (privateStack s) (private_stack_valid entry.stack)
      1432 (by change 1432 < 1488; decide)
    exact (entry.readable _ (.inr (.inl inside))).1
  · rw [back]
    exact entry.code _ retShared
  · rw [back]
    exact ⟨entry.callerExecutable _ retCode, .inl retShared⟩
  · rw [back]
    exact fun here => entry.noAlias _ retShared (.inl here)
  · rw [back]
    exact fun here => entry.noAlias _ retShared (.inr (.inr here))
  · rw [back]
    exact entry.sendReturnOutside

end Discv5.SendWhoareyou.X86_64

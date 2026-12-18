import ImportedProofs.Discv5OnHandshake.ARM64PutCopy

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedARM64
open Arm64 (State)
open Bucket.ARM64 (stack)
open DeriveKeys.ARM64 (ofWithin)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : State}

variable {text : Word → Prop} {entry ret : Word}

theorem put_writes (host : PutHost l entry ret s text) (st : PutStack l entry s)
    (area : PutAreas l) (args : PutArgs l s) (slot : SlotWindows l (selectedAtEntry s)) :
    WriteAccess entry ret s (selectedAtEntry s) := by
  refine ⟨host.image,fun i _ _ => host.stops i,
    fun i j hj => (st.outside (host.separate _ (host.own i j hj)).1).1,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,st.localAligned,fun j hj => (host.spill st j hj).1⟩
  · rw [args.write]
    simpa only [BitVec.add_zero] using host.read_at (off := 0) (width := 8) area.write (by decide)
  · rw [args.write]
    exact host.read_at (off := 8) area.write (by decide)
  · rw [args.read]
    simpa only [BitVec.add_zero] using host.read_at (off := 0) (width := 8) area.read (by decide)
  · rw [args.read]
    exact host.read_at (off := 8) area.read (by decide)
  · exact host.write_at (off := 72) slot.full (by decide)
  · rw [BitVec.add_assoc]
    exact host.write_at (off := 80) slot.full (by decide)
  · exact host.write_at (off := 88) slot.full (by decide)
  · rw [BitVec.add_assoc]
    exact host.write_at (off := 96) slot.full (by decide)
  · exact host.write_at (off := 104) slot.full (by decide)
  · rw [args.work]
    simpa only [BitVec.add_zero] using host.read_at (off := 0) (width := 8) area.clock (by decide)
  · exact host.write_at (off := 64) slot.full (by decide)
  · intro i j hj off mem bad
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    exact (host.separate _ (host.own i j hj)).2
      (window_hit (slot.tail off (by omega) (by omega)).1 bad)

theorem put_write_safe (v : l.Valid d) (host : PutHost l entry ret s text) (st : PutStack l entry s)
    (args : PutArgs l s) (slot : SlotWindows l (selectedAtEntry s)) :
    WriteSafety entry s (selectedAtEntry s) (fun a =>
      ¬(SessionFind.ARM64.stack (findEntryProxy entry s)).Contains a ∧
        ¬Copy.ARM64.Within (selectedAtEntry s) 64 a) := by
  have area := put_areas v
  have safe (a) (h : l.scratch.Contains a) :=
    And.intro (st.outside (fun bad => v.stackScratch _ ⟨bad,h⟩)).2
      (show ¬Copy.ARM64.Within (selectedAtEntry s) 64 a from
        fun bad => v.stateScratch _ ⟨window_hit slot.prefixArea bad,h⟩)
  constructor
  · intro i j hj
    have apart := host.separate _ (host.own i j hj)
    exact ⟨(st.outside apart.1).2,fun bad => apart.2 (window_hit slot.prefixArea bad)⟩
  · rw [args.write]
    exact fun j hj => safe _ (put_inside area.write j (by change j < 16; omega))
  · rw [args.write]
    exact fun j hj => safe _ (put_inside_add area.write 8 j (by change 8+j < 16; omega))
  · rw [args.read]
    exact fun j hj => safe _ (put_inside area.read j (by change j < 16; omega))
  · rw [args.read]
    exact fun j hj => safe _ (put_inside_add area.read 8 j (by change 8+j < 16; omega))
  · intro off mem j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    obtain ⟨w,apart⟩ := slot.tail off (by omega) (by omega)
    exact ⟨fun bad => v.stackState _ ⟨st.nested _ bad,put_inside w j hj⟩,
      fun bad => apart _ ⟨ofWithin _ slot.prefixArea.1 bad,
        Crypto.ARM64.Imported.caller_region_contains_offset _ w.1 j hj⟩⟩
  · rw [args.work]
    exact fun j hj => safe _ (put_inside area.clock j hj)
  · have abi := put_abi v st slot
    exact fun j hj k hk => ⟨abi.lookup j hj k hk,abi.copies j hj k hk⟩

end Discv5.OnHandshake.ARM64

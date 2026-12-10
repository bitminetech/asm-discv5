import Proofs.Discv5SetEndpointX86_64PeerEntry

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 4096

theorem peer_entry_fetch {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (away : ∀ i, i < Discv5.EntrySet.Image.x86_64.length → base + BitVec.ofNat 64 i ≠ a) :
    Discv5.EntrySet.X86_64.fetch base t = Discv5.EntrySet.X86_64.fetch base s := by
  have pc := congrArg Cpu.rip regs
  have bytes : Discv5.EntrySet.X86_64.memoryImage base t.mem = Discv5.EntrySet.X86_64.memoryImage base s.mem := by
    unfold Discv5.EntrySet.X86_64.memoryImage
    apply List.map_congr_left
    intro i inside
    rw [memory, Mem.read_write_ne _ _ _ _ (away i (List.mem_range.mp inside))]
  unfold Discv5.EntrySet.X86_64.fetch
  rw [pc, bytes]

theorem peer_copy_fetch {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (away : ∀ i, i < Discv5.Copy.Image.x86_64.length → base + BitVec.ofNat 64 i ≠ a) :
    Discv5.Copy.X86_64.fetch base t = Discv5.Copy.X86_64.fetch base s := by
  have pc := congrArg Cpu.rip regs
  have bytes : Discv5.Copy.X86_64.memoryImage base t.mem = Discv5.Copy.X86_64.memoryImage base s.mem := by
    unfold Discv5.Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro i inside
    rw [memory, Mem.read_write_ne _ _ _ _ (away i (List.mem_range.mp inside))]
  unfold Discv5.Copy.X86_64.fetch
  rw [pc, bytes]

theorem peer_store_fetch {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (away : ∀ i, i < Discv5.StoreBE.X86_64.imageBytes.length → base + BitVec.ofNat 64 i ≠ a) :
    Discv5.StoreBE.X86_64.fetch base t = Discv5.StoreBE.X86_64.fetch base s := by
  have pc := congrArg Cpu.rip regs
  have bytes : Discv5.StoreBE.X86_64.memoryImage base t.mem = Discv5.StoreBE.X86_64.memoryImage base s.mem := by
    unfold Discv5.StoreBE.X86_64.memoryImage
    apply List.map_congr_left
    intro i inside
    rw [memory, Mem.read_write_ne _ _ _ _ (away i (List.mem_range.mp inside))]
  unfold Discv5.StoreBE.X86_64.fetch
  rw [pc, bytes]

theorem peer_native_fetch {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (caller : ∀ i, i < Image.x86_64.length → base + BitVec.ofNat 64 i ≠ a)
    (entry : ∀ i, i < Discv5.EntrySet.Image.x86_64.length → entrySetTarget base + BitVec.ofNat 64 i ≠ a)
    (copy : ∀ i, i < Discv5.Copy.Image.x86_64.length → Discv5.EntrySet.X86_64.copyTarget (entrySetTarget base) + BitVec.ofNat 64 i ≠ a)
    (store : ∀ i, i < Discv5.StoreBE.X86_64.imageBytes.length → storeBETarget base + BitVec.ofNat 64 i ≠ a) :
    nativeFetch base t = nativeFetch base s := by
  unfold nativeFetch Discv5.EntrySet.X86_64.nativeFetch
  rw [peer_wrapper_fetch regs memory caller, peer_entry_fetch regs memory entry,
    peer_copy_fetch regs memory copy, peer_store_fetch regs memory store]

theorem wrapper_fetch_instruction {base : Val} {s : Cpu} {i : Instr}
    (h : fetch base s = some i) : PeerInstruction i := by
  unfold fetch decode at h
  dsimp only at h
  split at h
  · cases found : (encodings.find? (fun form =>
        (List.drop (s.rip-base).toNat (memoryImage base s.mem)).take form.1.length == form.1)) with
    | none =>
      simp only [found, Option.map_none] at h
      cases h
    | some form =>
      simp only [found, Option.map_some, Option.some.injEq] at h
      subst i
      exact wrapper_instructions_peer (List.mem_map.mpr ⟨form, List.mem_of_find?_eq_some found, rfl⟩)
  · contradiction

theorem entry_fetch_instruction {base : Val} {s : Cpu} {i : Instr}
    (h : Discv5.EntrySet.X86_64.fetch base s = some i) : EntryPeerInstruction i := by
  unfold Discv5.EntrySet.X86_64.fetch Discv5.EntrySet.X86_64.decode at h
  dsimp only at h
  split at h
  · cases found : (Discv5.EntrySet.X86_64.encodings.find? (fun form =>
        (List.drop (s.rip-base).toNat (Discv5.EntrySet.X86_64.memoryImage base s.mem)).take form.1.length == form.1)) with
    | none =>
      simp only [found, Option.map_none] at h
      cases h
    | some form =>
      simp only [found, Option.map_some, Option.some.injEq] at h
      subst i
      exact entry_instructions_peer (List.mem_map.mpr ⟨form, List.mem_of_find?_eq_some found, rfl⟩)
  · contradiction

end Discv5.SetEndpoint.X86_64

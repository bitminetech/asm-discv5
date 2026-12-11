import ImportedProofs.Discv5MessageDecrypt.X86_64.CopyMemory

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

def saves (s : Cpu) : Region := regionSlice (wrapperStack s) 2864 48

def staging (s : Cpu) : Region := regionSlice (wrapperStack s) 1536 1312

theorem pushSaves_outside {s : Cpu} {p : Val} (valid : (wrapperStack s).Valid) (outside : ¬(saves s).Contains p) :
    (pushSaves s).read p = s.mem.read p := by
  have valid' : (saves s).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ valid (show _ ≤ 2912 by decide)
  have atSave (off : Nat) (disp : Val) (rel : disp = 48#64 - BitVec.ofNat 64 off) :
      s.regs.get .rsp - disp = (saves s).base + BitVec.ofNat 64 off := by
    change s.regs.rsp - disp = s.regs.rsp - 2912#64 + 2864#64 + BitVec.ofNat 64 off
    rw [rel]
    bv_omega
  unfold pushSaves
  simp only
  rw [atSave 0 48#64 (by decide), atSave 8 40#64 (by decide), atSave 16 32#64 (by decide),
    atSave 24 24#64 (by decide), atSave 32 16#64 (by decide), atSave 40 8#64 (by decide)]
  rw [write64_outside valid' (off := 0) (show 0 + 8 ≤ 48 by decide) outside,
    write64_outside valid' (off := 8) (show 8 + 8 ≤ 48 by decide) outside,
    write64_outside valid' (off := 16) (show 16 + 8 ≤ 48 by decide) outside,
    write64_outside valid' (off := 24) (show 24 + 8 ≤ 48 by decide) outside,
    write64_outside valid' (off := 32) (show 32 + 8 ≤ 48 by decide) outside,
    write64_outside valid' (off := 40) (show 40 + 8 ≤ 48 by decide) outside]

theorem child_call_staging {s prepared : Cpu} {dest p : Val}
    (valid : (wrapperStack s).Valid) (sp : prepared.regs.get .rsp = privateStack s)
    (outside : ¬(staging s).Contains p) :
    (enterChild prepared dest).mem.read p = prepared.mem.read p := by
  have atStart : prepared.regs.get .rsp - 8#64 = (staging s).base + BitVec.ofNat 64 0 := by
    rw [sp, ← child_return_address]
    simp [staging, childReturn, regionSlice]
  change (prepared.mem.writeSize .q (prepared.regs.get .rsp - 8#64) (prepared.rip + 5#64)).read p = _
  rw [atStart]
  exact write64_outside (Crypto.HMACSHA256.regionSlice_valid _ _ _ valid (show _ ≤ 2912 by decide)) (show 8 ≤ 1312 by decide) outside

theorem sealed_header_staging {s guarded : Cpu} {p : Val}
    (valid : (wrapperStack s).Valid) (sp : guarded.regs.get .rsp = privateStack s)
    (outside : ¬(staging s).Contains p) :
    (sealedHeader guarded).read p = guarded.mem.read p := by
  have valid' : (staging s).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ valid (show _ ≤ 2912 by decide)
  have start : privateStack s = (staging s).base + 8#64 := by
    rw [private_stack_offset]
    change (wrapperStack s).base + 1544#64 = (wrapperStack s).base + 1536#64 + 8#64
    bv_omega
  unfold sealedHeader
  rw [sp, start]
  dsimp only
  rw [BitVec.add_assoc, BitVec.add_assoc]
  change (Mem.writeSize (Mem.writeSize (Mem.writeSize guarded.mem .q
      ((staging s).base + BitVec.ofNat 64 24) (guarded.regs.get .r15)) .q
      ((staging s).base + BitVec.ofNat 64 8) 1304#64) .q
      ((staging s).base + BitVec.ofNat 64 16) 24#64).read p = _
  rw [write64_outside valid' (off := 16) (show 16 + 8 ≤ 1312 by decide) outside,
    write64_outside valid' (off := 8) (show 8 + 8 ≤ 1312 by decide) outside,
    write64_outside valid' (off := 24) (show 24 + 8 ≤ 1312 by decide) outside]

theorem copy_dest_in_staging {s : Cpu} {packet : ByteList} {header : Header} {p : Val}
    (valid : (wrapperStack s).Valid) (fit : MatchingDecode packet.bytes header)
    (inside : (copyDestination s packet header).Contains p) :
    (staging s).Contains p := by
  let count := (sealed packet.bytes header).size
  have bound : count ≤ 1217 := by
    obtain ⟨_, _, decoded⟩ := fit
    exact decoded.sealed_size.2
  have staged : (staging s).Valid :=
    Crypto.HMACSHA256.regionSlice_valid _ _ _ valid (show _ ≤ 2912 by decide)
  have relation : (copyDestination s packet header).base = (staging s).base + 32#64 := by
    change (wrapperStack s).base + 1568#64 = (wrapperStack s).base + 1536#64 + 32#64
    bv_omega
  have same : copyDestination s packet header = regionSlice (staging s) 32 count := by
    exact Region.mk.injEq .. |>.mpr ⟨relation, rfl⟩
  rw [same] at inside
  exact regionSlice_inside (staging s) _ _ staged (by change 32 + count ≤ 1312; omega) p inside

end Discv5.MessageDecrypt.X86_64

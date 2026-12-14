import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86Gate
import ImportedProofs.Discv5ENRDecode.X86Length

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu}

theorem count_read (t : Cpu) (a : Authority)
    (read : DataPermitted a ⟨false, t.regs.get .rbx + 16#64, 8⟩) :
    DataGrants a Block.at55.ops t := by
  refine ⟨⟨[⟨false, t.regs.get .rbx + 16#64, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · change some [(⟨false, ({base := some .rbx, disp := 16} : Ea).addr t (t.rip + 4#64), 8⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    simp [Ea.addr, Ea.offset]
  · simpa using read

def lengthState (t : Cpu) :=
  if wireCount t = 0 then zeroChecked t else maxChecked (zeroChecked t)

def lengthTrace (t : Cpu) :=
  let first := parentTrace Block.at55.ops t
  if wireCount t = 0 then first else first ++ parentTrace Block.at68.ops (zeroChecked t)

theorem length_replay (pc : t.rip = base + 55#64) (live : t.ms = none)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    (read : DataPermitted a ⟨false, t.regs.get .rbx + 16#64, 8⟩) :
    LinkedReplay (family base layout) a t (lengthTrace t) (lengthState t) := by
  have target : canonical (base + 1158#64) = true := (code.code 1158 (by rw [size_eq]; decide)).1
  have first := zero_checked t live (by rw [pc, BitVec.add_assoc]; exact target)
  have run := Block.replay .at55 pc image code (count_read _ _ read) (by rw [first]; exact live)
  rw [first] at run
  by_cases empty : wireCount t = 0
  · simpa only [lengthTrace, lengthState, if_pos empty] using run
  have next : (zeroChecked t).rip = base + 68#64 := by
    simp only [zeroChecked, if_neg empty, pc, BitVec.add_assoc]; rfl
  have second := max_checked (zeroChecked t) live (by rw [next, BitVec.add_assoc]; exact target)
  have data : DataGrants a Block.at68.ops (zeroChecked t) :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have more := Block.replay .at68 next (run.keeps_code ⟨code.code, code.separate⟩ image)
    code data (by rw [second]; exact live)
  rw [second] at more
  simpa only [lengthTrace, lengthState, if_neg empty] using run.append more

theorem length_pc (pc : t.rip = base + 55#64) :
    (lengthState t).rip = if wireCount t = 0 ∨ 300 < (wireCount t).toNat
      then base + 1158#64 else base + 80#64 := by
  by_cases empty : wireCount t = 0
  · simp [lengthState, zeroChecked, empty, pc, BitVec.add_assoc]
  · simp [lengthState, zeroChecked, maxChecked, afterTest, countLoaded, show wireCount t ≠ 0#64 from empty, pc,
      Regs.get_set_same, BitVec.add_assoc]

theorem Frame.length (f : Frame s t) : Frame s (lengthState t) := by
  unfold lengthState
  split <;> exact ⟨f.live, f.stack, f.link, f.saved⟩

def badRecord (t : Cpu) : Cpu :=
  {t with regs := t.regs.set .rax 4#64, rip := t.rip + 5#64}

theorem bad_record (t : Cpu) (live : t.ms = none) :
    execute Block.at1158.ops t = badRecord t := by
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_imm _ _ _ live]
  rfl

def rejectEvents (base : Val) (s : Cpu) :=
  blockEvents base .at1158 {} ++ leaveEvents base s

theorem EntryRights.reject (h : EntryRights base layout a s)
    (pc : t.rip = base + 1158#64) (f : Frame s t) (image : loaded (chunks layout) base t) :
    ∃ events out, Limited 16 (family base layout) a t events out ∧ events = rejectEvents base s ∧
      Returned s (badRecord t) out ∧ out.regs.get .rax = 4 ∧ out.mem = t.mem := by
  have first := Block.replay .at1158 pc image h.code ⟨⟨[], rfl, by simp⟩, trivial⟩
    (by rw [bad_record t f.live]; exact f.live)
  rw [bad_record t f.live] at first
  have top : (badRecord t).rip = base + 1163#64 := by
    change t.rip + 5#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have post : Frame s (badRecord t) := ⟨f.live, f.stack, f.link, f.saved⟩
  have done := leave_effect s (badRecord t) post.live h.target post.stack post.link post.saved
  have tail := leave_replay top (first.keeps_code ⟨h.code.code, h.code.separate⟩ image) h.code
    (leave_grants post.live post.stack h.restore) done.live
  have firstEq : parentTrace Block.at1158.ops t = blockEvents base .at1158 {} := trace1158 f.live rfl pc
  exact ⟨_, _, ⟨first.append tail, by
    rw [List.length_append, Crypto.P256.PointLoad.X86_64.parent_trace_length,
      Crypto.P256.PointLoad.X86_64.parent_trace_length]
    decide⟩, by rw [firstEq, leave_events post top]; rfl, done, done.status, done.memory⟩

end Discv5.ENRDecode.X86_64

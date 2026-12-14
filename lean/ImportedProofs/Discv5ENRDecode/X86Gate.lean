import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86Guard

import ImportedProofs.Discv5ENRDecode.X86OrderEvents
import ImportedProofs.Discv5ENRDecode.X86TraceEntry
import ImportedProofs.Discv5ENRDecode.X86TraceExit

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

structure Frame (s t : Cpu) : Prop where
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp - 104#64
  link : t.mem.readSize .q (s.regs.get .rsp) = returnPC s
  saved : ∀ i : Fin 6, t.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
    s.regs.get (savedReg i)

structure EntryRights (base : Val) (layout : LinkLayout) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  target : canonical (returnPC s) = true
  image : loaded (chunks layout) base s
  code : CodeAuthority (chunks layout) base a
  reserve : ∀ off, off + 8 ≤ 48 → DataPermitted a ⟨true, savedBase s + BitVec.ofNat 64 off, 8⟩
  restore : ∀ off, off + 8 ≤ 56 → DataPermitted a ⟨false, savedBase s + BitVec.ofNat 64 off, 8⟩
  header : DataPermitted a ⟨false, s.regs.get .rsi, 8⟩
  apart : ∀ i < 8, 48 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - savedBase s).toNat

def checkedState (s : Cpu) := guardState (execute entry s)
def checkedTrace (s : Cpu) :=
  parentTrace entry s ++ parentTrace Block.at28.ops (execute entry s)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu}

theorem EntryRights.check (h : EntryRights base layout a s) :
    LinkedReplay (family base layout) a s (checkedTrace s) (checkedState s) := by
  have setup := entry_replay h.pc h.live h.image h.code h.reserve
  have facts := entry_effect s h.live
  have pc : (execute entry s).rip = base + 28#64 := by rw [facts.pc, h.pc]
  have read : DataPermitted a ⟨false, (execute entry s).regs.get .rbp, 8⟩ := by
    rw [facts.scratch]; exact h.header
  exact setup.append (guard_replay pc facts.live
    (setup.keeps_code ⟨h.code.code, h.code.separate⟩ h.image) h.code read)

theorem EntryRights.branch (h : EntryRights base layout a s) :
    (checkedState s).rip = if (s.mem.readSize .q (s.regs.get .rsi)).toNat < 10240
      then base + 1163#64 else base + 42#64 := by
  have f := entry_effect s h.live
  have header : capacity (execute entry s) = s.mem.readSize .q (s.regs.get .rsi) := by
    rw [capacity, f.scratch]
    exact Mem.readN_congr _ _ _ _ (fun i inside => entered_frame_keeps s h.live _ (h.apart i inside))
  simp only [checkedState, guardState, header, f.pc, h.pc, BitVec.add_assoc]
  rfl

theorem EntryRights.frame (h : EntryRights base layout a s) : Frame s (checkedState s) :=
  ⟨(entry_effect s h.live).live, (entry_effect s h.live).stack,
    entered_return_slot s h.live, entered_saved_slots s h.live⟩

theorem EntryRights.finish (h : EntryRights base layout a s) {trace}
    (prior : LinkedReplay (family base layout) a s trace t) (f : Frame s t)
    (pc : t.rip = base + 1163#64) :
    LinkedReplay (family base layout) a s (trace ++ parentTrace leave t) (execute leave t) ∧
    Returned s t (execute leave t) := by
  have facts := leave_effect s t f.live h.target f.stack f.link f.saved
  have image := prior.keeps_code ⟨h.code.code, h.code.separate⟩ h.image
  exact ⟨prior.append (leave_replay pc image h.code
    (leave_grants f.live f.stack h.restore) facts.live), facts⟩

def leaveEvents (base : Val) (s : Cpu) :=
  blockEvents base .at1163 {rsp := s.regs.rsp - 104#64}

theorem leave_events (f : Frame s t) (pc : t.rip = base + 1163#64) :
    parentTrace leave t = leaveEvents base s := by
  change parentTrace Block.at1163.ops t = _
  exact trace1163 f.live rfl pc f.stack

def checkEvents (base : Val) (s : Cpu) :=
  blockEvents base .at0 {rsp := s.regs.rsp} ++ blockEvents base .at28 {rbp := s.regs.rsi}

theorem EntryRights.events (h : EntryRights base layout a s) : checkedTrace s = checkEvents base s := by
  have f := entry_effect s h.live
  have pc : (execute entry s).rip = base + 28#64 := by rw [f.pc, h.pc]
  have head : parentTrace entry s = blockEvents base .at0 {rsp := s.regs.rsp} := by
    change parentTrace Block.at0.ops s = _
    exact trace0 h.live rfl (by change s.rip = base + 0#64; simp [h.pc]) rfl
  have last : parentTrace Block.at28.ops (execute entry s) = blockEvents base .at28 {rbp := s.regs.rsi} :=
    trace28 f.live rfl pc f.scratch
  rw [checkedTrace, head, last]; rfl

theorem EntryRights.small (h : EntryRights base layout a s)
    (short : (s.mem.readSize .q (s.regs.get .rsi)).toNat < 10240) :
    ∃ trace out, Limited 48 (family base layout) a s trace out ∧
      trace = checkEvents base s ++ leaveEvents base s ∧
      Returned s (checkedState s) out ∧ out.regs.get .rax = 1 ∧
      ∀ p, 48 ≤ (p - savedBase s).toNat → out.mem.read p = s.mem.read p := by
  obtain ⟨replay, returned⟩ := h.finish h.check h.frame (by rw [h.branch, if_pos short])
  refine ⟨_, _, ⟨replay, by
    simp only [checkedTrace, List.length_append, Crypto.P256.PointLoad.X86_64.parent_trace_length]
    decide⟩, by rw [h.events, leave_events h.frame (by rw [h.branch, if_pos short] : (checkedState s).rip = base + 1163#64)],
    returned, returned.status.trans (entry_effect s h.live).status, ?_⟩
  intro p outside
  rw [returned.memory]
  exact entered_frame_keeps s h.live p outside

end Discv5.ENRDecode.X86_64

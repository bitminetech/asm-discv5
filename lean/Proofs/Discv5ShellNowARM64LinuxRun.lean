import Proofs.Discv5ShellNowARM64LinuxSuccess

namespace Discv5.ShellNow.ARM64.Linux

open Arm64 Discv5.Baseline

def restored (s u : State) : State := (u.writeReg64 .sp s.sp).advancePC
def returned (s u : State) : State := (restored s u).setPC (continuation s)

def terminal (c : Completion) (s : State) : State :=
  match c.reply with
  | .time sample => returned s (calculated c s sample)
  | .error .. => returned s (chosen c s 15)

def trace (c : Completion) (s : State) : List Observation :=
  [quiet s 0, quiet s 1, quiet s 2, quiet s 3, trap s c, quiet s 5, quiet s 6, quiet s 7] ++
    (match c.reply with
     | .time _ => successTrace s
     | .error .. => []) ++ [quiet s 15, quiet s 16]

theorem finish (c : Completion) {s u : State} (entry : Entry s)
    (atSite : u.pc = sitePC s.pc 15) (live : u.status = .Running)
    (frame : Frame (buffer s) s.mem u.mem)
    (stack : u.sp = buffer s) (link : u.readReg64 .lr = continuation s) :
    Prefix s.pc (continuation s) c u [quiet s 15, quiet s 16] (returned s u) := by
  have restore : (program s.pc c).evalInst instructions[15]! u = restored s u := by
    have add : (program s.pc c).evalInst instructions[15]! u =
        (u.writeReg64 .sp (u.sp + 16#64)).advancePC := Discv5.Bucket.ARM64.add_imm s.pc u .sp .sp 16
    change (program s.pc c).evalInst instructions[15]! u =
      (u.writeReg64 .sp s.sp).advancePC
    rw [add, stack]
    have value : buffer s + 16#64 = s.sp := by
      exact BitVec.sub_add_cancel _ _
    rw [value]
  have edge := retire c entry ⟨15, by decide⟩ atSite live frame restore
  change Prefix s.pc (continuation s) c u [⟨u.pc, none, none⟩] (restored s u) at edge
  rw [atSite] at edge
  have atReturn : (restored s u).pc = sitePC s.pc 16 := by
    change u.pc + 4#64 = _
    rw [atSite, site_advance]
  have ret : (program s.pc c).evalInst instructions[16]! (restored s u) = returned s u := by
    change (restored s u).setPC (u.readReg64 .lr) = _
    rw [link]
    rfl
  have finish := retire c entry ⟨16, by decide⟩ atReturn live frame ret
  change Prefix s.pc (continuation s) c (restored s u)
    [⟨(restored s u).pc, none, none⟩] (returned s u) at finish
  rw [atReturn] at finish
  exact edge.append finish

theorem execute (c : Completion) {s : State} (entry : Entry s) :
    Returned s.pc (continuation s) c s (trace c s) (terminal c s) := by
  have before := (prepare c entry).append (status_trace c entry)
  cases reply : c.reply with
  | time sample =>
    have zero : c.reply.status = 0#64 := by rw [reply]; rfl
    rw [if_pos zero] at before
    have p15 : (calculated c s sample).pc = sitePC s.pc 15 := by
      change (((((((sitePC s.pc 8 + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) = _
      simp [sitePC, BitVec.add_assoc]
    have last := finish c entry p15 entry.running (memory_frame c _ _) rfl rfl
    have run := before.append ((success c entry sample reply).append last)
    simpa only [trace, terminal, reply, List.append_assoc, List.cons_append, List.nil_append] using run.returned rfl
  | error errno positive bounded =>
    have err : c.reply.status ≠ 0#64 := by
      rw [reply]
      exact error_nonzero errno positive bounded
    rw [if_neg err] at before
    have last := finish c (u := chosen c s 15) entry rfl entry.running (memory_frame c _ _) rfl rfl
    have run := before.append last
    simpa only [trace, terminal, reply, List.nil_append, List.append_assoc, List.cons_append] using run.returned rfl

theorem result (c : Completion) (s : State) :
    (terminal c s).readReg64 .x0 = Discv5.ShellNow.reference c.reply := by
  cases reply : c.reply with
  | time sample =>
    rw [terminal, reply]
    exact millis_reference sample
  | error errno positive bounded =>
    rw [terminal, reply]
    rfl

end Discv5.ShellNow.ARM64.Linux

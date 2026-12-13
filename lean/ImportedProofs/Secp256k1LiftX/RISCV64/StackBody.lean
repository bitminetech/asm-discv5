import ImportedProofs.Secp256k1LiftX.RISCV64.StackPower

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay Loaded checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op execute observations)
open Crypto.P256.ModPow.RISCV64 (run)

abbrev Trace := List (List Access)

structure StackCursor (initial here out : CPU) (seen remaining : Trace) : Prop where
  stack : StackReplay (images initial.pc) (initial.reg 2) initial seen here
  code : Loaded (images initial.pc) here.mem
  rest : Replay (images initial.pc) here remaining out

theorem StackCursor.start {s t : CPU} {events : Trace} (c : EntryResources s)
    (walk : Replay (images s.pc) s events t) : StackCursor s s t [] events :=
  ⟨.nil ⟨0#64, rfl, (BitVec.sub_zero _).symm⟩, c.ready.loaded, walk⟩

theorem StackCursor.consume {s t out : CPU} {seen after : Trace} {ops : List Op}
    {routine : Routine} {off : Nat} {depth endDepth : Addr}
    (c : EntryResources s) (path : StackCursor s t out seen (observations ops t ++ after))
    (code : checkFragment (images s.pc) routine off ops = true)
    (pc : t.pc = (images s.pc).address routine + BitVec.ofNat 64 off)
    (sp : t.reg 2 = s.reg 2 - depth) (bound : scanStack ops depth = some endDepth) :
    StackCursor s (execute ops t) out (seen ++ observations ops t) after ∧
      (execute ops t).reg 2 = s.reg 2 - endDepth := by
  obtain ⟨trace, sp, rest, loaded⟩ := stack_fragment_prefix code pc path.code bound sp path.rest (unique_instruction c)
  exact ⟨⟨path.stack.append trace, loaded, rest⟩, sp⟩

theorem StackCursor.finish {s t out : CPU} {seen : Trace}
    (path : StackCursor s t out seen []) : StackReplay (images s.pc) (s.reg 2) s seen out := by
  obtain ⟨trace, _, walk⟩ := path
  cases walk
  exact trace

theorem lift_pc {s t : CPU} {off : Nat} (position : t.pc = s.pc + BitVec.ofNat 64 off) :
    t.pc = (images s.pc).address .lift + BitVec.ofNat 64 off := by
  simpa [images, Routine.offset] using position

theorem StackCursor.frame {s out : CPU} {after : Trace} (c : EntryResources s)
    (position : StackCursor s s out [] (frameTrace s ++ after)) :
    StackCursor s (tagged s) out (frameTrace s) after := by
  have shape : StackCursor s s out [] (observations enterCode s ++
      (observations setup (run enterCode s) ++ (observations tagCode (started s) ++ after))) := by
    simpa only [frameTrace, List.append_assoc] using position
  have init : s.pc = s.pc + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  obtain ⟨enter, ep⟩ := shape.consume c (frame_sites_checked s.pc).1 (lift_pc init)
    (show s.reg 2 = s.reg 2 - 0#64 from (BitVec.sub_zero _).symm)
    (by decide +kernel : scanStack enterCode 0#64 = some 304#64)
  obtain ⟨args, ap⟩ := enter.consume c (frame_sites_checked s.pc).2.1 (lift_pc (enter_effect s).pc) ep
    (by decide +kernel : scanStack setup 304#64 = some 304#64)
  have tagPC : (started s).pc = s.pc + BitVec.ofNat 64 0x2a := by
    change (run setup (run enterCode s)).pc = _
    rw [(setup_effect _).pc, (enter_effect s).pc, BitVec.add_assoc]; rfl
  obtain ⟨tag, _⟩ := args.consume c (tag_site_checked s.pc) (lift_pc tagPC) ap
    (by decide +kernel : scanStack tagCode 304#64 = some 304#64)
  exact tag

theorem StackCursor.coordinate {s out : CPU} {after : Trace} (c : EntryResources s)
    (tag : recognizedTag (tagInput s))
    (path : StackCursor s (tagged s) out (frameTrace s) (observations coordinateCode (tagged s) ++ after)) :
    StackCursor s (checked s) out (frameTrace s ++ observations coordinateCode (tagged s)) after := by
  change recognizedTag (s.mem.read8 (s.reg 11)) at tag
  have effect := tag_effect s c.input_not_saved
  have pc : (tagged s).pc = s.pc + BitVec.ofNat 64 0x38 := by rw [effect.pc, if_pos tag]
  exact (path.consume c (coordinate_site_checked s.pc) (lift_pc pc) effect.stack
    (by decide +kernel : scanStack coordinateCode 304#64 = some 304#64)).1

private theorem input_position {s : CPU} (c : EntryResources s) (k : Constants s)
    (tag : recognizedTag (tagInput s)) (bound : (coordinateInput s).value < prime) :
    (checked s).pc = s.pc + BitVec.ofNat 64 WriteSite.input.offset ∧ (checked s).reg 2 = s.reg 2 - 304#64 := by
  change recognizedTag (s.mem.read8 (s.reg 11)) at tag
  have effect := tag_effect s c.input_not_saved
  obtain ⟨pc, _, _, _, sp, _⟩ := coordinate_dispatch (tagged s)
  refine ⟨?_, sp.trans effect.stack⟩
  change (run coordinateCode (tagged s)).pc = _
  rw [pc, effect.pc, if_pos tag, c.tagged_x, c.tagged_modulus, k.modulus, if_pos bound, BitVec.add_assoc]
  rfl

theorem StackCursor.begin {s out : CPU} {after : Trace} (c : EntryResources s) (k : Constants s)
    (tag : recognizedTag (tagInput s)) (range : (coordinateInput s).value < prime)
    (path : StackCursor s s out [] (startTrace s ++ after)) :
    StackCursor s (readyToEncode s) out (startTrace s) after := by
  have start : StackCursor s s out [] (frameTrace s ++ (observations coordinateCode (tagged s) ++
      (observations WriteSite.input.code (checked s) ++ after))) := by
    simpa only [startTrace, List.append_assoc] using path
  have coord := (start.frame c).coordinate c tag
  have whereAt := input_position c k tag range
  exact (coord.consume c (WriteSite.input.code_checked s.pc) (lift_pc whereAt.1) whereAt.2
    (by decide +kernel : scanStack WriteSite.input.code 304#64 = some 304#64)).1

theorem StackCursor.write {s here out : CPU} {seen after : Trace} (c : EntryResources s) (site : WriteSite)
    (position : here.pc = s.pc + BitVec.ofNat 64 site.offset) (sp : here.reg 2 = s.reg 2 - 304#64)
    (path : StackCursor s here out seen (observations site.code here ++ after)) :
    StackCursor s (execute site.code here) out (seen ++ observations site.code here) after := by
  have cert : scanStack site.code 304#64 = some 304#64 := by cases site <;> decide +kernel
  exact (path.consume c (site.code_checked s.pc) (lift_pc position) sp cert).1

set_option maxRecDepth 30000 in
theorem StackCursor.field {s here out : CPU} {seen after : Trace} (c : EntryResources s) (k : FieldSite)
    (ptr : FieldPointers s here k.call)
    (path : StackCursor s here out seen (k.call.fieldEvents k.op here ++ after)) :
    StackCursor s (k.fieldAfter here) out (seen ++ k.call.fieldEvents k.op here) after := by
  have start : StackCursor s here out seen (observations k.call.code here ++
      (observations (nativeFieldCode k.op) (k.call.entered here) ++ after)) := by
    simpa only [CallSite.fieldEvents, List.append_assoc] using path
  have callScan : scanStack k.call.code 304#64 = some 304#64 := by cases k <;> decide +kernel
  obtain ⟨called, sp⟩ := start.consume c (k.call.code_checked s.pc) (lift_pc ptr.pc) ptr.stack callScan
  have entry : EnteredChild k.call s.pc here (k.call.entered here) := k.call.enters ptr.pc
  have target : (k.call.entered here).pc = (images s.pc).address (fieldRoutine k.op) + BitVec.ofNat 64 0 := by
    rw [show (BitVec.ofNat 64 0 : Addr) = 0#64 from rfl, BitVec.add_zero, entry.pc]
    cases k <;> rfl
  have childScan : scanStack (nativeFieldCode k.op) 304#64 = some 304#64 := by cases k <;> decide +kernel
  have body := called.consume c (field_checked s.pc k.op) target sp childScan
  have execution (ops : List Crypto.AES128CTR.RISCV64.Op) (entry : CPU) :
      execute (ops.map .core) entry = Crypto.P256.ModAdd.RISCV64.execute ops entry := by
    induction ops generalizing entry with
    | nil => rfl
    | cons op tail ih => exact ih (op.step entry)
  have same : execute (nativeFieldCode k.op) (k.call.entered here) = k.fieldAfter here := by
    exact execution _ _
  have cursor := body.1
  change StackCursor s (execute (nativeFieldCode k.op) (k.call.entered here)) out
    ((seen ++ observations k.call.code here) ++ observations (nativeFieldCode k.op) (k.call.entered here)) after at cursor
  rw [same] at cursor
  simpa only [CallSite.fieldEvents, ← List.append_assoc] using cursor

theorem StackCursor.radicand {s out : CPU} {after : Trace} (c : EntryResources s) (k : Constants s)
    (tag : recognizedTag (tagInput s)) (range : (coordinateInput s).value < prime)
    (prepared : RadicandReady s) (path : StackCursor s s out [] (radicandTrace s ++ after)) :
    StackCursor s (computedRadicand s) out (radicandTrace s) after := by
  have path' : StackCursor s s out [] (startTrace s ++
      (FieldSite.encode.call.fieldEvents FieldSite.encode.op (readyToEncode s) ++
      (FieldSite.squareX.call.fieldEvents FieldSite.squareX.op (encodedX s) ++
      (FieldSite.cube.call.fieldEvents FieldSite.cube.op (squaredX s) ++
      (FieldSite.radicand.call.fieldEvents FieldSite.radicand.op (cubedX s) ++ after))))) := by
    simpa only [radicandTrace, List.append_assoc] using path
  exact ((((path'.begin c k tag range).field c .encode prepared.encode).field c .squareX prepared.square).field
    c .cube prepared.cube).field c .radicand prepared.add

theorem StackCursor.leave {s here out : CPU} {seen : Trace} (c : EntryResources s)
    (pc : here.pc = s.pc + BitVec.ofNat 64 0x2a8) (sp : here.reg 2 = s.reg 2 - 304#64)
    (path : StackCursor s here out seen (observations leaveCode here)) :
    StackReplay (images s.pc) (s.reg 2) s (seen ++ observations leaveCode here) out := by
  have traces : StackCursor s here out seen (observations leaveCode here ++ []) := by simpa using path
  exact (traces.consume c (frame_sites_checked s.pc).2.2 (lift_pc pc) sp
    (by decide +kernel : scanStack leaveCode 304#64 = some 0#64)).1.finish

end Discv5.Imported.Secp256k1LiftX.RISCV64

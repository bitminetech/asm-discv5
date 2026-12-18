import ImportedProofs.Discv5HandleMessage.X86_64ReadField

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open Crypto.Baseline (Authority)
open Rlp.Baseline (Event SafeTrace)
open OnPong.X86_64 (Returned)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {auth : Authority} {d : SendMessage.Input}
  {size : RLPDecode.Site.admits .message body}

open Rlp.Reference (itemAt)

theorem image_preserved {m n : Mem} (entry : SaveEntry initial)
    (before : ImageLoaded initial.rip m)
    (same : ∀ q, (callerCode initial).Contains q → n.read q = m.read q) :
    ImageLoaded initial.rip n := by
  unfold ImageLoaded at *
  rw [← before]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have hit : (callerCode initial).Contains (initial.rip + BitVec.ofNat 64 i) :=
    Bucket.X86_64.offset_in entry.codeValid (List.mem_range.mp hi)
  rw [same _ hit]

theorem link_image (entry : SaveEntry initial) (before : ImageLoaded initial.rip s.mem)
    (back : Address) (sep : CodeFree initial (s.regs.rsp-8#64)) :
    ImageLoaded initial.rip (s.push .q back).mem := by
  apply image_preserved entry before
  intro q inside
  apply Bucket.X86_64.writeN_outside s.mem (s.regs.rsp-8#64) q back 8
  rintro k hk rfl
  exact sep k hk inside

theorem read_root {dest : Address} (v : l.Valid d) (held : Tagged l tag s)
    (data : Prepared l m body (decodeCall initial.rip dest (enterState initial.rip l s)).mem.read)
    (input : Rlp.Baseline.Entry RLPDecode.X86.target .decode (decoder l body size).call pl auth (decodeCall initial.rip dest (enterState initial.rip l s)))
    (separate : ∀ q, ProtectedByte l q → ¬pl.stack.Contains q)
    (entry : SaveEntry initial)
    (before : ImageLoaded initial.rip (decodeCall initial.rip dest (enterState initial.rip l s)).mem)
    (free : ∀ q, (callerCode initial).Contains q → ¬pl.stack.Contains q ∧ ¬(OnPong.itemsArea l).Contains q)
    (valid : canonical (sitePC initial.rip 71) = true) :
    let call := decodeCall initial.rip dest (enterState initial.rip l s)
    ∃ t events, RLPDecode.X86.target.run pl auth (fun _ bytes => bytes)
        (2048 * (1 + body.size)) call = some (t,events) ∧
      Returned call t ∧ events.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl auth [] events ∧
      RLPDecode.X86.target.callsAndEffects .decode call events ∧
      RLPDecode.X86.target.timing call events ∧
      RLPDecode.X86.target.disclosures (decoder l body size).call call t events ∧
      Envelope l (byteView t.mem) body tag t.regs.rax.toNat (inspect tag body) ∧
      Retained l (byteView call.mem) (byteView t.mem) ∧
      (∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
        t.mem.read q = call.mem.read q) ∧
      ∃ z xs, Replay initial.rip (continuation initial) t xs z ∧ xs.length ≤ 10 ∧
        z.mem = t.mem ∧ Carried s z ∧ Tagged l tag z ∧ Retained l (byteView call.mem) (byteView z.mem) ∧
        ((Cursor initial 71 z ∧
        ((inspect tag body = .malformed ∧ xs = decodeFailedTrace initial.rip) ∨
         (inspect tag body = .nonList ∧ xs = decodeFailedTrace initial.rip ++ rootTrace initial.rip l))) ∨
       (Cursor initial 33 z ∧ z.regs.r15 = l.scratch.base ∧
          xs = decodeFailedTrace initial.rip ++ rootTrace initial.rip l ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l (byteView z.mem) rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l (byteView z.mem) body tag fields (inspect tag body))) := by
  let call := decodeCall initial.rip dest (enterState initial.rip l s)
  obtain ⟨t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep⟩ :=
    decode_run v tag data input separate
  obtain ⟨pc,live,pre⟩ := decoder_carried ret
  have work := (pre.tagged held).work
  have bytes : (∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
        t.mem.read q = call.mem.read q) := fun q h k => parser_frame input path q h k
  have image : ImageLoaded initial.rip t.mem :=
    image_preserved entry before (fun q h => bytes q (free q h).1 (free q h).2)
  have here : Cursor initial 27 t := ⟨pc,live,image⟩
  obtain ⟨z,xs,steps,limit,eq,branch,decision⟩ :=
    decide_root entry here work rfl result valid
  have carried := pre.trans (root_carried branch)
  have stable : Retained l (byteView call.mem) (byteView z.mem) := by
    rw [eq]
    exact keep
  exact ⟨t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep,bytes,
    z,xs,steps,limit,eq,carried,carried.tagged held,stable,decision⟩

end Discv5.HandleMessage.X86_64

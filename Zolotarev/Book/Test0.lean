module
public import Zolotarev.Book.Polynomials
public import Zolotarev.Book.Cone
@[expose] public section

namespace Zolotarev.Book

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem test0 : Pascal.test 24 20 polynomials.1 = true := by
  decide +kernel

end Zolotarev.Book
